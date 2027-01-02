#!/usr/bin/env python3
"""Convert a paper's LaTeX source to a single self-contained HTML page.

    python3 tools/tex2html.py The-Remnant-of-Jacob.tex

writes The-Remnant-of-Jacob.html next to the source.

Why an HTML edition: a PDF stores text as separate lines, so a phone reading
it aloud pauses at the end of every line. HTML text reflows, and each
paragraph here is written out as one unbroken line of text.

The converter understands only the LaTeX these papers use. It stops with an
error on anything it does not recognise instead of silently dropping it, so
a new command means adding a case here, not a hole in the published page.
"""

import argparse
import datetime
import html
import pathlib
import re
import sys

UP, DOWN = "\u2191", "\u2193"  # arrows for the links between headings and references

# Some viewers (in-app previews, for example) scroll to a link's destination
# without setting the URL fragment, so CSS :target never applies there. This
# script marks the destination with the class "landed" on every in-page click.
LANDED_JS = """<script>
document.addEventListener("click", function (e) {
  var a = e.target.closest && e.target.closest('a[href^="#"]');
  if (!a) return;
  var el = document.getElementById(decodeURIComponent(a.getAttribute("href").slice(1)));
  if (!el) return;
  document.querySelectorAll(".landed").forEach(function (x) { x.classList.remove("landed"); });
  el.classList.add("landed");
});
</script>
"""

CSS = """
:root {
  color-scheme: light dark;
  --bg: #fdfcf9; --fg: #1c1b19; --soft: #3a3732; --muted: #6b665e;
  --rule: #dcd7cd; --link: #1d4ed8;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #16171a; --fg: #e6e3dc; --soft: #cfcbc2; --muted: #9a958b;
    --rule: #34353a; --link: #8ab4ff;
  }
}
html { -webkit-text-size-adjust: 100%; text-size-adjust: 100%; }
body {
  margin: 0; background: var(--bg); color: var(--fg);
  font: 1.125rem/1.6 Charter, "Bitstream Charter", "Iowan Old Style",
        "Palatino Linotype", Georgia, serif;
}
main { max-width: 40rem; margin: 0 auto; padding: 2rem 1.25rem 5rem; }
a { color: var(--link); text-underline-offset: 0.15em; }
header { text-align: center; margin-bottom: 2rem; }
h1 { font-size: 2rem; line-height: 1.15; margin: 1.5rem 0 0.5rem; text-wrap: balance; }
.subtitle { font-size: 1.3rem; line-height: 1.3; margin: 0 0 1.25rem; color: var(--soft); text-wrap: balance; }
.byline, .formats { margin: 0.2rem 0; color: var(--muted); font-size: 1rem; }
.abstract { border-block: 1px solid var(--rule); padding: 1rem 0 0; font-size: 1rem; }
nav.toc { margin: 2rem 0 3rem; font-size: 1rem; }
nav.toc h2 { font-size: 1.15rem; margin: 0 0 0.5rem; }
nav.toc ol { list-style: none; margin: 0; padding: 0; }
nav.toc ol ol { padding-left: 1.5rem; }
nav.toc li { margin: 0.3rem 0; }
nav.toc a { text-decoration: none; }
h2 { font-size: 1.45rem; line-height: 1.25; margin: 2.75rem 0 0.75rem; }
h3 { font-size: 1.15rem; line-height: 1.3; margin: 2rem 0 0.5rem; }
h2, h3 { scroll-margin-top: 1rem; }
.secnum { margin-right: 0.5em; }
p { margin: 0 0 1rem; }
blockquote {
  margin: 1rem 0; padding: 0 0 0 1rem; border-left: 3px solid var(--rule);
  color: var(--soft);
}
blockquote.italic { font-style: italic; }
blockquote p:last-child { margin-bottom: 0; }
.vref { font-style: normal; }
.sc { font-variant-caps: small-caps; font-style: normal; letter-spacing: 0.02em; }
.table-wrap { overflow-x: auto; margin: 1rem 0 1.5rem; }
table { border-collapse: collapse; width: 100%; font-size: 0.95rem; line-height: 1.4; }
th, td { text-align: left; vertical-align: top; padding: 0.4rem 0.9rem 0.4rem 0; }
thead th { border-bottom: 1px solid var(--fg); }
.center { text-align: center; }
.nw { white-space: nowrap; }
article > ul, article > ol { padding-left: 1.4rem; }
article > ul li, article > ol li { margin: 0.4rem 0; }
dt { font-weight: bold; margin-top: 0.9rem; }
dd { margin: 0 0 0 1.25rem; }
ol.refs { list-style: none; padding: 0; counter-reset: ref; }
ol.refs li { counter-increment: ref; position: relative; padding-left: 2.4rem; margin-bottom: 0.6rem; scroll-margin-top: 1rem; }
ol.refs li::before { content: "[" counter(ref) "]"; position: absolute; left: 0; }
@media print {
  body { font-size: 11pt; background: #fff; color: #000; }
  main { max-width: none; padding: 0; }
  .formats { display: none; }
}
""".strip()

# Font and layout switches that mean nothing on a reflowing page.
IGNORED = {"upshape", "small", "RaggedRight", "raggedright", "centering", "noindent"}

BLOCK_RE = re.compile(
    r"""
      (?P<blank>\n[ \t]*\n\s*)
    | \\begin\{(?P<begin>[a-zA-Z*]+)\}
    | \\(?P<head>section\*?|subsection\*?|paragraph)(?=\s*\{)
    | \\(?P<cmd>appendix|label|addcontentsline|tableofcontents|newpage|clearpage|bigskip
               |thispagestyle|setlength|renewcommand|newgeometry|enlargethispage|restoregeometry|fancyhfoffset)(?![a-zA-Z])
    """,
    re.X,
)


# Words joined by a LaTeX tie (~). Charter draws the no-break space wider than
# an ordinary one, so tied words get a normal space inside a no-wrap span.
TIE_RE = re.compile("[^\\s<>]+(?:\u00a0[^\\s<>]+)+")


class ConversionError(Exception):
    pass


def strip_comments(tex):
    lines = []
    for line in tex.split("\n"):
        if line.lstrip().startswith("%"):
            continue  # a comment-only line vanishes, newline and all
        lines.append(re.sub(r"(?<!\\)%.*", "", line))
    return "\n".join(lines)


def read_group(s, i, open_ch="{", close_ch="}"):
    """Return (contents, index after the closing delimiter) for the group at s[i:]."""
    while i < len(s) and s[i].isspace():
        i += 1
    if i >= len(s) or s[i] != open_ch:
        raise ConversionError(f"expected {open_ch!r} near: {s[max(0, i - 40):i + 40]!r}")
    depth, j = 0, i
    while j < len(s):
        ch = s[j]
        if ch == "\\":
            j += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ConversionError(f"unclosed {open_ch!r} near: {s[i:i + 60]!r}")


def plain_text(fragment):
    return html.unescape(re.sub(r"<[^>]+>", "", fragment))



# With "% html: back-links", every in-page link from the paragraphs to the reference
# list gets a link back: the reference number [n] and each superscript letter in the
# reference list jump back to the place in the paragraphs that pointed to them, so a
# reader can go back and forth between the paragraphs and the references.

# With "% html: first-screen", the title and the tract's text fill the first screen of the
# device, like page 1 of the PDF, and the references begin one screen down. The text's type
# grows or shrinks to fill the screen, between three quarters of and twice the normal size. It is
# fitted to the smallest visible height seen since the page opened, so a toolbar appearing while
# reading (Messenger, or Safari's bars) cannot push the text off the first screen, and scrolling
# does not resize it.
FIRST_SCREEN_CSS = """
.first-screen { min-height: 100vh; min-height: 100svh; }
html, body { overflow-anchor: none; }
.fs-inner { padding-bottom: 1rem; }"""

FIRST_SCREEN_JS = """<script>
(function () {
  var s = document.querySelector('.first-screen'), inner = s && s.querySelector('.fs-inner');
  if (!inner) return;
  var main = document.querySelector('main') || document.body, min;
  var base = parseFloat(getComputedStyle(document.body).fontSize), max = base * 2;
  min = base * 0.75;
  // measure the small viewport (Safari with its bars showing), which does not change while
  // scrolling, so the text is sized once and does not resize as the bars hide and show
  var probe = document.createElement('div');
  probe.style.cssText = 'position:absolute;top:0;left:0;width:1px;height:100vh;height:100svh;visibility:hidden;pointer-events:none';
  document.body.appendChild(probe);
  // the visible height: the smaller of the small viewport and the window, because in-app browsers
  // (Messenger, Facebook) can report a small viewport taller than what shows. The visual viewport
  // is not used: it shrinks while Safari's page is pulled down or zoomed, which is not a new screen
  function visible() {
    return Math.floor(Math.min(probe.offsetHeight, window.innerHeight));
  }
  // the text is fitted to the smallest visible height seen since the page was opened (or
  // reopened), after the browser has settled. A toolbar appearing later (Messenger, or Safari
  // showing its bars) can only shrink that height, once; it never grows back while reading,
  // so the text always fits the first screen and does not change size as you scroll
  var usedH = 0, lastW = 0;
  function fit(force) {
    var w = window.innerWidth, vh = visible();
    if (force || w !== lastW) { lastW = w; usedH = vh; }
    else if (vh < usedH) {
      // a smaller height counts only if it lasts (a toolbar that stays), not while the page is
      // being pulled or bounced past the top
      clearTimeout(pending);
      pending = setTimeout(function () {
        if (window.scrollY >= 0 && visible() < usedH) { usedH = visible(); apply(); }
      }, 400);
      return;
    }
    else return;
    apply();
  }
  var pending;
  function apply() {
    var atTop = window.scrollY <= 1;
    var vh = usedH;
    var h = vh, lo = min, hi = max, best = min;
    inner.style.fontSize = base + 'px';
    inner.style.lineHeight = '';
    main.style.fontSize = '';
    for (var i = 0; i < 12; i++) {
      var m = (lo + hi) / 2;
      inner.style.fontSize = m + 'px';
      if (inner.offsetHeight <= h) { best = m; lo = m; } else { hi = m; }
    }
    inner.style.fontSize = best + 'px';
    // the last step in type size leaves part of a line empty at the bottom; open the line
    // spacing just enough to take it up, so the text reaches the bottom of the screen
    var lh = parseFloat(getComputedStyle(inner).lineHeight), used = inner.offsetHeight;
    if (lh && used < h) inner.style.lineHeight = Math.min(lh * h / used, best * 2) + 'px';
    while (inner.offsetHeight > h && parseFloat(inner.style.lineHeight) > lh) inner.style.lineHeight = (parseFloat(inner.style.lineHeight) - 0.5) + 'px';
    // the references below take the same size as the text, so they do not look small beside it
    main.style.fontSize = Math.max(best, base) + 'px';
    // page 1 is exactly the fitted height, so the space before the references stays the same
    s.style.minHeight = h + 'px';
    // a page that was at the top stays at the top after the text is refitted
    if (atTop && window.scrollY !== 0) window.scrollTo(0, 0);
  }
  fit(true);
  window.addEventListener('resize', function () { fit(false); });
  // reopening the page (going back to it in Messenger) restores it from memory; fit it again
  function settle() { setTimeout(function () { fit(true); }, 700); }
  window.addEventListener('pageshow', function () { fit(true); settle(); });
  settle();
  window.addEventListener('orientationchange', function () { setTimeout(function () { fit(true); }, 300); });
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(function () { fit(true); });
})();
</script>
"""

def add_back_links(content):
    def mark_source(m):
        target = m.group(1)
        if target in seen:
            return m.group(0)
        seen.add(target)
        return m.group(0).replace("<a ", f'<a id="from-{target}" ', 1)
    seen = set()
    content = re.sub(r'<a href="#((?:ref-r|refverse-)[^"]+)"[^>]*>', mark_source, content)
    # reference letters: <span id="refverse-1a"><sup ...></sup> -> link the sup back
    def back_letter(m):
        t = m.group(1)
        if t not in seen:
            return m.group(0)
        return f'<span id="{t}"><a href="#from-{t}" aria-hidden="true" tabindex="-1">{m.group(2)}</a>'
    content = re.sub(r'<span id="(refverse-[^"]+)">(<sup [^>]*></sup>)', back_letter, content)
    # where the reference entry itself links elsewhere (a companion page), the letter
    # becomes the link back and the rest of the entry keeps its own link
    def back_letter_linked(m):
        t, href, sup = m.group(1), m.group(2), m.group(3)
        if t not in seen:
            return m.group(0)
        return f'<span id="{t}"><a href="#from-{t}" aria-hidden="true" tabindex="-1">{sup}</a><a href="{href}">'
    content = re.sub(r'<span id="(refverse-[^"]+)"><a href="([^"#][^"]*)">(<sup [^>]*></sup>)', back_letter_linked, content)
    # reference numbers: <li id="ref-rN"> -> a visible [N] that links back
    def back_num(m):
        t, n = m.group(1), m.group(2)
        if t not in seen:
            return m.group(0)
        return f'<li id="{t}" class="back"><a href="#from-{t}" class="num mark" aria-hidden="true" tabindex="-1" data-mark="[{n}]"></a>'
    content = re.sub(r'<li id="(ref-r(\d+))">', back_num, content)
    return content

class Converter:
    def __init__(self, tex, pdf_name, version_def=""):
        # a paper can ask for links without underlines with the comment line
        # "% html: no-link-underline" anywhere in its source
        self.no_link_underline = bool(re.search(r"^%\s*html:\s*no-link-underline\s*$", tex, re.M))
        # "% html: silent-superscripts" keeps superscripts visible but hidden
        # from screen readers, so marks such as fragment letters are not read aloud
        # "% html: flush-references" sets each reference entry flush with the left margin,
        # its [n] label inline, instead of hanging the label in a column of its own
        self.flush_refs = bool(re.search(r"^%\s*html:\s*flush-references\s*$", tex, re.M))
        # "% html: no-contents" leaves out the table of contents
        self.no_contents = bool(re.search(r"^%\s*html:\s*no-contents\s*$", tex, re.M))
        # "% html: highlight-targets" tints whatever a link lands on (CSS :target),
        # so the reader can see the destination at once
        self.highlight_targets = bool(re.search(r"^%\s*html:\s*highlight-targets\s*$", tex, re.M))
        self.silent_sup = bool(re.search(r"^%\s*html:\s*silent-superscripts\s*$", tex, re.M))
        self.back_links = bool(re.search(r"^%\s*html:\s*back-links\s*$", tex, re.M))
        self.title_only = bool(re.search(r"^%\s*html:\s*title-only\s*$", tex, re.M))
        self.pdf_link_at_end = bool(re.search(r"^%\s*html:\s*pdf-link-at-end\s*$", tex, re.M))
        self.first_screen = bool(re.search(r"^%\s*html:\s*first-screen\s*$", tex, re.M))
        self.pdf_name = pdf_name
        tex = strip_comments(tex)
        preamble, sep, rest = tex.partition("\\begin{document}")
        if not sep:
            raise ConversionError("no \\begin{document}")
        self.body = rest.partition("\\end{document}")[0]

        # \newcommand{\name}{body} and \newcommand{\name}[1]{body}
        self.macros = {}
        for m in re.finditer(r"\\newcommand\{\\([a-zA-Z]+)\}(?:\[(\d)\])?", preamble):
            body, _ = read_group(preamble, m.end())
            self.macros[m.group(1)] = (int(m.group(2) or 0), body)
        # \newenvironment{name}{...\begin{quote}...}{...}: a quotation block, italic or not
        self.quote_envs = {"quote": False}
        for m in re.finditer(r"\\newenvironment\{([a-zA-Z]+)\}", preamble):
            begin, _ = read_group(preamble, m.end())
            if "\\begin{quote}" in begin:
                self.quote_envs[m.group(1)] = "\\itshape" in begin
        # gitversion.def, written by the build, overrides \docversion and \docdate
        version_def = strip_comments(version_def)
        for m in re.finditer(r"\\renewcommand\{\\([a-zA-Z]+)\}", version_def):
            body, _ = read_group(version_def, m.end())
            self.macros[m.group(1)] = (0, body)
        if self.macros.get("docdate", (0, ""))[1].strip() == "\\today":
            today = datetime.date.today()
            self.macros["docdate"] = (0, f"{today:%B} {today.day}, {today.year}")
        m = re.search(r"pdfauthor=\{([^}]*)\}", preamble)
        self.author = m.group(1) if m else ""

        self.out = []          # finished HTML blocks
        self.toc = []          # (level, number, title_html, id)
        self.labels = {}       # label -> (number, id)
        self.cites = {}        # bib key -> number
        self.ids = set()
        self.last_heading = None  # (level, number, title_html, id)
        self.in_appendix = False
        self.sec = 0
        self.sub = 0

    # ---- inline text ---------------------------------------------------

    def numeral(self, num):
        """A heading's Roman numeral, drawn by the stylesheet when the paper asks for
        silent marks, so Speak Selection does not read it; otherwise plain text."""
        if self.silent_sup:
            return f'<span class="mark" aria-hidden="true" data-mark="{num}."></span>'
        return f"<span>{num}.</span>"

    def arrow(self, ch):
        """An arrow drawn by the stylesheet when the paper asks for silent marks,
        so it is seen but not selected or read aloud; otherwise plain text."""
        if self.silent_sup:
            return f'<span class="mark" aria-hidden="true" data-mark="{ch}"></span>'
        return ch

    def inline(self, s):
        out, i, n = [], 0, len(s)
        while i < n:
            c = s[i]
            if c == "\\":
                m = re.compile(r"\\([a-zA-Z]+\*?|.)", re.S).match(s, i)
                if not m:
                    raise ConversionError("dangling backslash")
                name, i = m.group(1), m.end()
                if name[0].isalpha():
                    while i < n and s[i].isspace():  # TeX eats the space after a command name
                        i += 1
                    i = self.command(name, s, i, out)
                elif name.isspace():
                    out.append(" ")
                elif name == "\\":  # forced line break, with optional [extra space]
                    if i < n and s[i] == "[":
                        _, i = read_group(s, i, "[", "]")
                    while i < n and s[i].isspace():
                        i += 1
                    out.append("<br>")
                elif name in "&%#_$":
                    out.append(html.escape(name))
                else:
                    raise ConversionError(f"unsupported \\{name} near: {s[max(0, i - 40):i + 40]!r}")
            elif c == "{":
                inner, i = read_group(s, i)
                out.append(self.inline(inner))
            elif c == "~":
                out.append("\u00a0")
                i += 1
            elif s.startswith("---", i):
                out.append("\u2014")
                i += 3
            elif s.startswith("--", i):
                out.append("\u2013")
                i += 2
            elif s.startswith("``", i):
                out.append("\u201c")
                i += 2
            elif s.startswith("''", i):
                out.append("\u201d")
                i += 2
            elif c == "`":
                out.append("\u2018")
                i += 1
            elif c == "'":
                out.append("\u2019")
                i += 1
            elif c.isspace():
                while i < n and s[i].isspace():
                    i += 1
                out.append(" ")  # never a newline: one paragraph, one line
            elif c in "}$&#^_":
                raise ConversionError(f"unsupported {c!r} near: {s[max(0, i - 40):i + 40]!r}")
            else:
                out.append(html.escape(c, quote=False))
                i += 1
        return TIE_RE.sub(lambda m: '<span class="nw">' + m.group(0).replace("\u00a0", " ") + "</span>", "".join(out))

    def command(self, name, s, i, out):
        wrap = {"emph": "em", "textit": "em", "textbf": "strong", "underline": "u"}
        if name in wrap:
            arg, i = read_group(s, i)
            out.append(f"<{wrap[name]}>{self.inline(arg)}</{wrap[name]}>")
        elif name == "textsc":
            arg, i = read_group(s, i)
            out.append(f'<span class="sc">{self.inline(arg)}</span>')
        elif name == "sechead":
            # \sechead{numeral}{title}: a section heading that links down to its references
            num, i = read_group(s, i)
            title, i = read_group(s, i)
            num = html.escape(num.strip())
            # The heading is a flex row, so a wrapped heading lines up under the start of
            # its own text (a hanging indent), not under the numeral at the left margin.
            # A period and line break written after the heading are taken into it.
            tail = ""
            m = re.match(r"\.\s*\\\\\s*", s[i:])
            if m:
                tail, i = ".", i + m.end()
            row = "display:flex;gap:0.3em"
            out.append(f'<span id="sec-{num}" class="sechead" style="{row}">{self.numeral(num)}'
                       f'<a href="#refs-{num}" style="{row}">{self.arrow(DOWN)}<span><u>{self.inline(title)}</u>{tail}</span></a></span>')
        elif name == "topic":
            # \topic{phrase}: the descriptive phrase after a reference, in smaller type
            arg, i = read_group(s, i)
            out.append(f'<span class="topic" style="font-size:0.85em">{self.inline(arg)}</span>')
        elif name == "texthebrew":
            arg, i = read_group(s, i)
            out.append(f'<span lang="he" dir="rtl">{self.inline(arg)}</span>')
        elif name == "textgreek":
            arg, i = read_group(s, i)
            out.append(f'<span lang="el">{self.inline(arg)}</span>')
        elif name == "vref":
            arg, i = read_group(s, i)
            out.append(f'<span class="vref">({self.inline(arg)})</span>')
        elif name == "textsuperscript":
            arg, i = read_group(s, i)
            if self.silent_sup:
                # drawn by the stylesheet, so the mark is seen but is not part of
                # the text: it cannot be selected, copied or spoken by Speak Selection
                out.append(f'<sup class="mark" aria-hidden="true" data-mark="{html.escape(arg.strip())}"></sup>')
            else:
                out.append(f"<sup>{self.inline(arg)}</sup>")
        elif name == "hypertarget":
            target, i = read_group(s, i)
            arg, i = read_group(s, i)
            out.append(f'<span id="{html.escape(target.strip())}">{self.inline(arg)}</span>')
        elif name == "href":
            url, i = read_group(s, i)
            arg, i = read_group(s, i)
            # a link that holds only a silent superscript is hidden from screen
            # readers and taken out of the tab order, as WAI-ARIA requires
            only_sup = self.silent_sup and re.fullmatch(r"\\textsuperscript\{[^{}]*\}", arg.strip())
            extra = ' aria-hidden="true" tabindex="-1"' if only_sup else ""
            out.append(f'<a href="{html.escape(url.strip().replace(chr(92) + "#", "#"))}"{extra}>{self.inline(arg)}</a>')
        elif name == "hyperlink":
            # \hyperlink{target}{text}: a link to a \hypertarget on the same page
            target, i = read_group(s, i)
            arg, i = read_group(s, i)
            only_sup = self.silent_sup and re.fullmatch(r"\\textsuperscript\{[^{}]*\}", arg.strip())
            extra = ' aria-hidden="true" tabindex="-1"' if only_sup else ""
            out.append(f'<a href="#{html.escape(target.strip())}"{extra}>{self.inline(arg)}</a>')
        elif name == "ldots":
            out.append("\u2026")
        elif name == "cite":
            arg, i = read_group(s, i)
            out.append(f"\x00CITE:{arg}\x00")
        elif name == "ref":
            arg, i = read_group(s, i)
            out.append(f"\x00REF:{arg}\x00")
        elif name in IGNORED:
            pass
        elif name in self.macros:
            nargs, body = self.macros[name]
            for k in range(1, nargs + 1):
                arg, i = read_group(s, i)
                body = body.replace(f"#{k}", arg)
            out.append(self.inline(body))
        else:
            raise ConversionError(f"unsupported command \\{name} near: {s[max(0, i - 60):i + 40]!r}")
        return i

    # ---- blocks --------------------------------------------------------

    def make_id(self, title_html):
        words = plain_text(title_html).lower().replace("\u2019", "")
        base = re.sub(r"[^a-z0-9]+", "-", words).strip("-") or "section"
        ident, k = base, 2
        while ident in self.ids:
            ident, k = f"{base}-{k}", k + 1
        self.ids.add(ident)
        return ident

    def heading(self, kind, title):
        title_html = self.inline(title).strip()
        ident = self.make_id(title_html)
        if kind == "section*":
            level, number = 1, ""
        elif kind == "subsection*":
            level, number = 2, ""
        elif kind == "section":
            self.sec, self.sub = self.sec + 1, 0
            level, number = 1, self.sec_number()
        else:
            self.sub += 1
            level, number = 2, f"{self.sec_number()}.{self.sub}"
        self.last_heading = (level, number, title_html, ident)
        if number:
            self.toc.append(self.last_heading)
        num = f'<span class="secnum">{number}</span> ' if number else ""
        self.out.append(f'<h{level + 1} id="{ident}">{num}{title_html}</h{level + 1}>')

    def sec_number(self):
        return chr(ord("A") + self.sec - 1) if self.in_appendix else str(self.sec)

    def paragraphs(self, tex):
        return [f"<p>{self.inline(p).strip()}</p>" for p in re.split(r"\n[ \t]*\n", tex) if p.strip()]

    def blocks(self, s, lead=""):
        para = []

        def flush():
            nonlocal para, lead
            text = self.inline("".join(para)).strip()
            if text or lead:
                self.out.append(f"<p>{lead}{text}</p>")
            para, lead = [], ""

        pos = 0
        while True:
            m = BLOCK_RE.search(s, pos)
            if not m:
                para.append(s[pos:])
                break
            para.append(s[pos:m.start()])
            pos = m.end()
            if m.group("blank"):
                flush()
            elif m.group("begin"):
                flush()
                env = m.group("begin")
                end = f"\\end{{{env}}}"
                stop = s.find(end, pos)
                if stop < 0:
                    raise ConversionError(f"no {end}")
                self.environment(env, s[pos:stop])
                pos = stop + len(end)
            elif m.group("head"):
                flush()
                title, pos = read_group(s, pos)
                if m.group("head") == "paragraph":
                    lead = f"<strong>{self.inline(title).strip()}</strong> "
                else:
                    self.heading(m.group("head"), title)
            else:
                cmd = m.group("cmd")
                if cmd == "appendix":
                    flush()
                    self.in_appendix, self.sec, self.sub = True, 0, 0
                elif cmd == "label":
                    label, pos = read_group(s, pos)
                    if not self.last_heading:
                        raise ConversionError(f"\\label{{{label}}} before any heading")
                    self.labels[label] = (self.last_heading[1], self.last_heading[3])
                elif cmd == "addcontentsline":
                    for _ in range(3):
                        _, pos = read_group(s, pos)
                    if self.last_heading and self.last_heading not in self.toc:
                        self.toc.append(self.last_heading)
                elif cmd in ("newpage", "clearpage", "bigskip", "restoregeometry"):
                    flush()
                elif cmd in ("newgeometry", "enlargethispage", "fancyhfoffset"):
                    _, pos = read_group(s, pos)  # page layout only; nothing to show in HTML
                elif cmd == "thispagestyle":
                    _, pos = read_group(s, pos)
                elif cmd == "setlength":
                    for _ in range(2):
                        _, pos = read_group(s, pos)
                elif cmd == "renewcommand":
                    what, pos = read_group(s, pos)
                    _, pos = read_group(s, pos)
                    if what != "\\arraystretch":
                        raise ConversionError(f"unsupported \\renewcommand{{{what}}}")
        flush()

    def environment(self, env, inner):
        if env in self.quote_envs:
            tag = '<blockquote class="italic">' if self.quote_envs[env] else "<blockquote>"
            self.out.append(tag + "\n" + "\n".join(self.paragraphs(inner)) + "\n</blockquote>")
        elif env == "center":
            if "\\begin{tabular}" in inner:
                self.blocks(inner)
            else:
                self.out += [p.replace("<p>", '<p class="center">', 1) for p in self.paragraphs(inner)]
        elif env in ("itemize", "enumerate"):
            self.item_list(env, inner)
        elif env == "tabular":
            self.tabular(inner)
        elif env == "description":
            self.description(inner)
        elif env == "thebibliography":
            self.bibliography(inner)
        else:
            raise ConversionError(f"unsupported environment {env}")

    def tabular(self, inner):
        _, i = read_group(inner, 0)  # column spec
        head, body = [], []
        for chunk in re.split(r"\\\\", inner[i:]):
            if "\\hline" in chunk:  # everything above the rule is the header
                head, body = head + body, []
                chunk = chunk.replace("\\hline", "")
            if chunk.strip():
                body.append([self.inline(c).strip() for c in re.split(r"(?<!\\)&", chunk)])

        def rows(cells, tag):
            return "\n".join("<tr>" + "".join(f"<{tag}>{c}</{tag}>" for c in r) + "</tr>" for r in cells)

        self.out.append(
            '<div class="table-wrap"><table>\n'
            + (f"<thead>\n{rows(head, 'th')}\n</thead>\n" if head else "")
            + f"<tbody>\n{rows(body, 'td')}\n</tbody>\n</table></div>"
        )

    def item_list(self, env, inner):
        if inner.lstrip().startswith("["):
            _, i = read_group(inner, 0, "[", "]")
            inner = inner[i:]
        tag = "ul" if env == "itemize" else "ol"
        items = [f"<li>{self.inline(item).strip()}</li>" for item in re.split(r"\\item(?![a-zA-Z])", inner)[1:]]
        self.out.append(f"<{tag}>\n" + "\n".join(items) + f"\n</{tag}>")

    def description(self, inner):
        if inner.lstrip().startswith("["):
            _, i = read_group(inner, 0, "[", "]")
            inner = inner[i:]
        parts = ["<dl>"]
        for item in re.split(r"\\item(?![a-zA-Z])", inner)[1:]:
            term, i = read_group(item, 0, "[", "]")
            parts.append(f"<dt>{self.inline(term).strip()}</dt>\n<dd>{self.inline(item[i:]).strip()}</dd>")
        parts.append("</dl>")
        self.out.append("\n".join(parts))

    def bibliography(self, inner):
        _, i = read_group(inner, 0)  # widest-label argument
        inner = re.sub(r"\\addcontentsline\{[^}]*\}\{[^}]*\}\{[^}]*\}", "", inner[i:])
        ident = self.make_id("References")
        self.toc.append((1, "", "References", ident))
        self.out.append(f'<h2 id="{ident}">References</h2>')
        # \refgroup{title} puts a title over the references that follow it
        parts, open_list = [], False
        tokens = re.split(r"(\\refgroup\{[^}]*\}(?:\{[^}]*\})?|\\bibitem(?![a-zA-Z]))", inner)
        k = 1
        while k < len(tokens):
            tok = tokens[k]
            if tok.startswith("\\refgroup"):
                if open_list:
                    parts.append("</ol>")
                    open_list = False
                args = re.findall(r"\{([^}]*)\}", tok)
                if len(args) == 2:
                    # \refgroup{numeral}{title}: the title links back up to its section
                    num, title = html.escape(args[0]), self.inline(args[1])
                    # A flex row, as for the section headings, so a wrapped heading lines up
                    # under the start of its own text with the same spacing after the numeral
                    row = "display:flex;gap:0.3em"
                    parts.append(f'<h3 class="refgroup" id="refs-{num}" style="{row}">{self.numeral(num)}<a href="#sec-{num}" style="{row}">'
                                 f'{self.arrow(UP)}<span><u>{title}</u></span></a></h3>')
                else:
                    title = self.inline(args[0])
                    parts.append(f'<h3 class="refgroup">{title}</h3>')
                k += 2
                continue
            item = tokens[k + 1]
            key, i = read_group(item, 0)
            self.cites[key] = len(self.cites) + 1
            if not open_list:
                start = self.cites[key]
                # the [n] labels come from a CSS counter, which ignores start, so a
                # list that continues the numbering also resets the counter to match
                parts.append('<ol class="refs">' if start == 1 else f'<ol class="refs" start="{start}" style="counter-reset: ref {start - 1}">')
                open_list = True
            parts.append(f'<li id="ref-{html.escape(key)}">{self.inline(item[i:]).strip()}</li>')
            k += 2
        if open_list:
            parts.append("</ol>")
        self.out.append("\n".join(parts))

    # ---- whole document ------------------------------------------------

    def resolve(self, text):
        def ref(m):
            label = m.group(1)
            if label not in self.labels:
                raise ConversionError(f"undefined \\ref{{{label}}}")
            number, ident = self.labels[label]
            return f'<a href="#{ident}">{number}</a>'

        def cite(m):
            links = []
            for key in (k.strip() for k in m.group(1).split(",")):
                if key not in self.cites:
                    raise ConversionError(f"undefined \\cite{{{key}}}")
                if self.silent_sup:
                    # drawn by the stylesheet, so Speak Selection does not read the number
                    links.append(f'<a href="#ref-{html.escape(key)}" class="mark" aria-hidden="true" tabindex="-1" data-mark="[{self.cites[key]}]"></a>')
                else:
                    links.append(f'<a href="#ref-{html.escape(key)}">{self.cites[key]}</a>')
            if self.silent_sup:
                return ", ".join(links)
            return "[" + ", ".join(links) + "]"

        text = re.sub("\x00REF:([^\x00]*)\x00", ref, text)
        return re.sub("\x00CITE:([^\x00]*)\x00", cite, text)

    def toc_html(self):
        parts, open_sub = ['<nav class="toc" aria-label="Contents">', "<h2>Contents</h2>", "<ol>"], False
        for k, (level, number, title, ident) in enumerate(self.toc):
            num = f'<span class="secnum">{number}</span> ' if number else ""
            link = f'<a href="#{ident}">{num}{title}</a>'
            nxt = self.toc[k + 1][0] if k + 1 < len(self.toc) else 1
            if level == 1:
                parts.append(f"<li>{link}" + ("\n<ol>" if nxt == 2 else "</li>"))
            else:
                parts.append(f"<li>{link}</li>" + ("\n</ol></li>" if nxt == 1 else ""))
        parts += ["</ol>", "</nav>"]
        return "\n".join(parts)

    def convert(self):
        body = self.body
        abstract, cover = [], []
        m = re.search(r"\\begin\{titlepage\}(.*?)\\end\{titlepage\}", body, re.S)
        if not m:
            # a one-page paper has no title page: its cover is the first
            # center block, when that block holds the title
            m = re.search(r"\\begin\{center\}((?:(?!\\end\{center\}).)*\\doctitle.*?)\\end\{center\}", body, re.S)
        if m:
            front, _, _ = m.group(1).partition("\\begin{minipage}")
            # the cover's lines, top to bottom: title, [subtitle], author, date
            for line in re.findall(r"\{((?:[^{}]|\{[^{}]*\})*)\\par\}", front):
                cover.append(re.sub(r"^(\s*\\(LARGE|Large|large|bfseries)(?![a-zA-Z]))+", "", line))
            a = re.search(r"\\textbf\{Abstract\.\}(.*?)\\end\{minipage\}", m.group(1), re.S)
            if a:
                saved, self.out = self.out, []
                self.blocks(a.group(1), lead="<strong>Abstract.</strong> ")
                abstract, self.out = self.out, saved
            body = body[:m.start()] + body[m.end():]

        self.blocks(body)
        content = self.resolve("\n\n".join(self.out))
        if self.back_links:
            content = add_back_links(content)

        def macro(name, fallback=""):
            """A preamble macro's text, or else a line of the cover."""
            return self.inline(self.macros[name][1] if name in self.macros else fallback).strip()

        title = macro("doctitle", cover[0] if cover else "")
        subtitle = macro("docsubtitle", cover[1] if len(cover) >= 4 else "")
        date = macro("docdate", cover[-1] if len(cover) >= 2 else "")
        version = macro("docversion")
        if not self.author and len(cover) >= 3:
            self.author = plain_text(self.inline(cover[-2]).strip())
        full_title = f"{title}: {subtitle}" if subtitle else title
        try:
            iso = datetime.datetime.strptime(plain_text(date), "%B %d, %Y").date().isoformat()
            date_html = f'<time datetime="{iso}">{date}</time>'
        except ValueError:
            date_html = date
        byline = " \u00b7 ".join(x for x in (html.escape(self.author), version, date_html) if x)
        opening = plain_text(abstract[0]).removeprefix("Abstract. ") if abstract else ""
        first_sentence = re.split(r"(?<=[.!?])\s", opening, maxsplit=1)[0]
        pdf = html.escape(self.pdf_name)

        head = [
            "<!doctype html>",
            '<html lang="en">',
            "<head>",
            '<meta charset="utf-8">',
            '<meta name="viewport" content="width=device-width, initial-scale=1">',
            *(['<meta name="apple-mobile-web-app-capable" content="yes">', '<meta name="mobile-web-app-capable" content="yes">', '<meta name="apple-mobile-web-app-status-bar-style" content="default">'] if self.first_screen else []),
            f"<title>{full_title}</title>",
            f'<meta name="author" content="{html.escape(self.author)}">',
        ]
        if first_sentence:
            head.append(f'<meta name="description" content="{html.escape(first_sentence)}">')
        head += [
            f'<link rel="alternate" type="application/pdf" href="{pdf}">',
            f"<style>\n{CSS}" + ("\nol.refs li.back::before { content: none; }\nol.refs li.back > a.num { margin-right: 0.3em; }" if self.back_links else "") + ("\na { text-decoration: none; }" if self.no_link_underline else "") + (FIRST_SCREEN_CSS if self.first_screen else "") + ("\nbody { margin-top: 0; }\nmain { padding-top: 0; }\nheader { margin-top: 0; margin-bottom: 0.75rem; }\nh1 { font-size: 1.5rem; margin: 0; padding-top: 0; text-decoration: underline; }\nh1:has(a) { text-decoration: none; }\nh1 a { text-decoration: underline; text-underline-offset: auto; }" if self.title_only else "") + ("\n.mark::before { content: attr(data-mark); }\n.mark { user-select: none; -webkit-user-select: none; }" if self.silent_sup else "") + ("\nol.refs li { padding-left: 0; }\nol.refs li::before { position: static; margin-right: 0.3em; }" if self.flush_refs else "") + ("\n:target, .landed { background: rgba(255, 210, 0, 0.3); border-radius: 3px; scroll-margin-top: 1rem; }" if self.highlight_targets else "") + "\n</style>",
            "</head>",
            "<body>",
            "<main>",
            "<article>",
            "<header>",
            f"<h1>{title}</h1>",
        ]
        # "% html: title-only" shows just the title and the PDF link at the top of the page
        title_only = self.title_only
        if subtitle and not title_only:
            head.append(f'<p class="subtitle">{subtitle}</p>')
        if not title_only:
            head.append(f'<p class="byline">{byline}</p>')
        # "% html: pdf-link-at-end" moves the PDF link from the top of the page to the very bottom
        formats = f'<p class="formats">Also available as a <a href="{pdf}">PDF</a></p>'
        head += [
            *([] if self.pdf_link_at_end else [formats]),
            "</header>",
        ]
        if abstract:
            head.append('<section class="abstract">\n' + self.resolve("\n".join(abstract)) + "\n</section>")
        if self.first_screen:
            # the title and the tract's text fill the first screen; the references begin one screen down
            body_html = "\n".join(head) + "\n\n" + content
            # the title and the References heading link to each other, so a reader who has lost the
            # top of page 1 (as after the Google app's pull-to-refresh) can tap back to it
            body_html = body_html.replace("<main>", '<main>\n<a id="top"></a>', 1)
            body_html = re.sub(r"<h1>(.*?)</h1>", r'<h1><a href="#references" style="color:inherit">\1</a></h1>', body_html, count=1, flags=re.S)
            body_html = body_html.replace('<h2 id="references">References</h2>', '<h2 id="references"><a href="#top" style="color:inherit">References</a></h2>', 1)
            i = body_html.index("<header>")
            j = body_html.find('<h2 id="references">')
            if j > i:
                body_html = body_html[:i] + '<section class="first-screen"><div class="fs-inner">\n' + body_html[i:j] + '</div></section>\n\n' + body_html[j:]
            head, content = [body_html], ""
        return "\n".join(head) + "\n\n" + ("" if self.no_contents else self.toc_html() + "\n\n") + content + ("\n\n" + formats if self.pdf_link_at_end else "") + "\n\n</article>\n</main>\n" + (LANDED_JS if self.highlight_targets else "") + (FIRST_SCREEN_JS if self.first_screen else "") + "</body>\n</html>\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("tex", type=pathlib.Path, help="LaTeX source file")
    ap.add_argument("-o", "--output", type=pathlib.Path, help="output file (default: the source name with .html)")
    args = ap.parse_args()
    out = args.output or args.tex.with_suffix(".html")
    try:
        def_file = args.tex.parent / "gitversion.def"
        version_def = def_file.read_text(encoding="utf-8") if def_file.exists() else ""
        page = Converter(args.tex.read_text(encoding="utf-8"), args.tex.with_suffix(".pdf").name, version_def).convert()
    except ConversionError as e:
        sys.exit(f"tex2html: {e}")
    out.write_text(page, encoding="utf-8")
    print(f"wrote {out} ({len(page):,} bytes)")


if __name__ == "__main__":
    main()
