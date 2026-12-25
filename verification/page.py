"""Results as a table in Markdown, and as one self-contained HTML page."""
import html
import json

MARKS = {"pass": "✅ pass", "fail": "❌ fail", "stopped": "⏸ not finished", "outdated": "⚠️ outdated",
         "not run": "○ not run"}


def duration(s):
    s = int(s)
    if s < 60:
        return f"{s} s"
    return f"{s // 60} min {s % 60} s" if s < 3600 else f"{s // 3600} h {s % 3600 // 60} min"


def size(n):
    return "" if not n else f"{n / 1e9:.1f} GB" if n >= 1e8 else f"{n / 1e6:.0f} MB"


def log_link(row, base):
    """The path of the log or report relative to the page, if it is there."""
    if not row["record"]:
        return None
    for path in (base / row["source"], row["record"]["dir"]):
        for name in ("report.json", "log.txt", "log.txt.gz"):
            if (path / name).is_file() and path.is_relative_to(base):
                return (path / name).relative_to(base).as_posix()


PEAK, TOTAL = "Largest single process memory used", "Peak memory, all processes together"


def link_name(path):
    return path.rsplit("/", 1)[-1].split(".")[0]


def table(rows, base):
    for row in rows:
        r = row["record"]
        # The kernel's row carries the time and memory of the run that both parts share.
        measured = r and row["check"]["kind"] != "compare"
        time = duration(row["seconds"]) if measured else ""
        if measured and row["sessions"] > 1:
            time += f" in {row['sessions']} sessions"
        yield {"mark": MARKS[row["state"]], "state": row["state"], "title": row["check"]["title"],
               "shows": row["check"]["shows"], "detail": row["detail"] if r else "", "time": time,
               "peak": size(row["peak"]) if measured else "", "total": size(row["total"]) if measured else "",
               "finished": r["finished"][:16].replace("T", " ") if r else "",
               "log": log_link(row, base)}


def machines(rows):
    found = {}
    for row in rows:
        if row["record"]:
            e = row["record"]["environment"]
            text = (f"{e['cpu']}, {e['cores']} cores, {e['memory_gb']} GB of memory, {e['os']}. {e['lean']}. "
                    f"Commit {e['commit'][:12]}{' plus uncommitted edits' if e['uncommitted_changes'] else ''}. "
                    f"Source fingerprint {row['record']['fingerprint'][:12]}.")
            found.setdefault(text, []).append(row["check"]["id"])
    return found


def still_open(rows):
    return [row["check"].get("open", row["check"]["title"]) for row in rows if row["state"] != "pass"]


NOTES = [
    "Not finished means that the check was stopped before it gave an answer. It is not a rejection.",
    "The source fingerprint covers every file except documentation and this tool. If the files change after a check "
    "ran, its result is shown as outdated and no longer counts.",
    "Largest single process memory used is the most physical memory that any one process held at one moment.",
    "Peak memory, all processes together is the highest sum over all processes running at the same moment, sampled "
    "about every 10 seconds. Lean processes share the compiled files they have open, and the sum counts that memory once "
    "for each process, so it overstates builds. A short spike can be missed. Neither figure includes swapped-out memory.",
    "Build times add up all sessions of a resumed build.",
    "Formal checks show that the proof establishes the formal statement. People still have to judge whether "
    "that statement says what is intended.",
]


def markdown(project, rows, base):
    level = project.level(rows)
    out = [f"# Verification of: {project.config['title']}", "", project.config["claim"], "",
           f"**Status: {level['label']}.** {level['summary']}".rstrip(), "",
           *([f"**Still open:** {', '.join(left)}.", ""] if (left := still_open(rows)) else []),
           f"| Check | Result | Detail | Time | {PEAK} | {TOTAL} | Finished (UTC) | Log |",
           "|---|---|---|---|---|---|---|---|"]
    for t in table(rows, base):
        detail = t["detail"].replace("|", "\\|")
        out.append(f"| **{t['title']}**<br>{t['shows']} | {t['mark']} | {detail} | {t['time']} | {t['peak']} | {t['total']} | "
                   f"{t['finished']} | {'[' + link_name(t['log']) + '](' + t['log'] + ')' if t['log'] else ''} |")
    out += ["", "## Machines", ""]
    out += [f"- {text} Checks: {', '.join(ids)}." for text, ids in machines(rows).items()]
    out += ["", "## Reading this table", "", *(f"- {n}" for n in NOTES)]
    out += ["", "To repeat the checks, see [verification/README.md](../README.md)." if base.name != "runs" else ""]
    return "\n".join(out).rstrip() + "\n"


STYLE = """
:root{color-scheme:light dark;--bg:#fff;--ink:#191919;--soft:#666;--line:#e7e7e7;--axis:#c2c2c2;--blue:#257de0;--ok:#006c10;--bad:#c22f30}
@media(prefers-color-scheme:dark){:root{--bg:#191919;--ink:#efefef;--soft:#9c9c9c;--line:#303030;--axis:#474747;--blue:#338ced;--ok:#53c556;--bad:#eb6263}}
*{box-sizing:border-box}body{margin:0 auto;padding:32px 20px 64px;max-width:1120px;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,sans-serif}
h1{font-size:24px;line-height:1.25;margin:0 0 8px}h2{font-size:17px;margin:36px 0 10px}p{margin:0 0 10px;max-width:75ch}
.soft,th{color:var(--soft)}small{font-size:13px}.level{font-weight:600}.scroll{overflow-x:auto}
table{border-collapse:collapse;width:100%;font-size:14px}th{text-align:left;font-weight:500}td,th{padding:9px 14px 9px 0;border-bottom:1px solid var(--line);vertical-align:top}
td.n{white-space:nowrap;font-variant-numeric:tabular-nums}td.d{overflow-wrap:anywhere;min-width:200px}
.pass{color:var(--ok)}.fail{color:var(--bad)}a{color:var(--blue)}
.bar{height:10px;border-radius:5px;background:var(--line);overflow:hidden;margin:12px 0}.bar i{display:block;height:100%;background:var(--blue)}
.facts{display:flex;flex-wrap:wrap;gap:8px 32px;margin:12px 0}.facts b{display:block;font-size:19px;font-weight:600;font-variant-numeric:tabular-nums}
.charts h2{margin-top:12px}.charts{display:grid;grid-template-columns:repeat(auto-fit,minmax(300px,1fr));gap:24px;margin-top:20px}figure{margin:0}figcaption{font-size:13px}
svg{display:block;width:100%;height:150px;overflow:visible}svg text{fill:var(--soft);font-size:11px}pre{white-space:pre-wrap;overflow-wrap:anywhere;font-size:13px}
"""

SCRIPT = """
const S=JSON.parse(document.getElementById('samples').textContent),NS='http://www.w3.org/2000/svg';
const el=(p,n,a,t)=>{const e=document.createElementNS(NS,n);for(const k in a)e.setAttribute(k,a[k]);if(t!=null)e.textContent=t;p.append(e);return e};
const clock=s=>s<3600?Math.round(s/60)+' min':(s/3600).toFixed(1)+' h';
document.querySelectorAll('figure').forEach(f=>{
 const svg=f.querySelector('svg'),out=f.querySelector('output'),key=f.dataset.key,scale=+f.dataset.scale,unit=f.dataset.unit;
 const W=svg.clientWidth||400,H=150,L=4,B=20,T=14,xm=Math.max(...S.map(p=>p.t),1),ym=Math.max(...S.map(p=>p[key]/scale),1e-9)*1.08;
 const x=t=>L+(W-2*L)*t/xm,y=v=>H-B-(H-B-T)*v/ym,show=v=>(v>=100||scale==1?Math.round(v).toLocaleString('en'):v.toFixed(1))+' '+unit;
 svg.setAttribute('viewBox',`0 0 ${W} ${H}`);
 for(const k of [0,.5,1]){const v=ym/1.08*k;el(svg,'line',{x1:L,x2:W-L,y1:y(v),y2:y(v),stroke:k?'var(--line)':'var(--axis)'});if(k)el(svg,'text',{x:L,y:y(v)-3},show(v))}
 el(svg,'text',{x:L,y:H-5},'start');el(svg,'text',{x:W-L,y:H-5,'text-anchor':'end'},clock(xm));
 el(svg,'polyline',{points:S.map(p=>x(p.t)+','+y(p[key]/scale)).join(' '),fill:'none',stroke:'var(--blue)','stroke-width':2,'stroke-linejoin':'round'});
 const rule=el(svg,'line',{y1:T,y2:H-B,stroke:'var(--axis)',visibility:'hidden'}),dot=el(svg,'circle',{r:4,fill:'var(--blue)',stroke:'var(--bg)','stroke-width':2,visibility:'hidden'});
 const last=S[S.length-1];out.textContent=show(last[key]/scale)+' now';
 svg.onpointermove=e=>{const t=(e.offsetX-L)/(W-2*L)*xm,p=S.reduce((a,b)=>Math.abs(b.t-t)<Math.abs(a.t-t)?b:a);
  rule.setAttribute('x1',x(p.t));rule.setAttribute('x2',x(p.t));dot.setAttribute('cx',x(p.t));dot.setAttribute('cy',y(p[key]/scale));
  for(const m of [rule,dot])m.setAttribute('visibility','visible');out.textContent=show(p[key]/scale)+' at '+clock(p.t)};
 svg.onpointerleave=()=>{for(const m of [rule,dot])m.setAttribute('visibility','hidden');out.textContent=show(last[key]/scale)+' now'};
});
"""


def live_section(project, s):
    e = html.escape
    title = e(s["check"]["title"])
    facts = [("Elapsed", duration(s["elapsed"]))]
    bar = ""
    if s["modules"]:
        share = s["size_fraction"] or 0
        bar = f'<div class="bar" role="progressbar" aria-valuenow="{share * 100:.0f}"><i style="width:{share * 100:.2f}%"></i></div>'
        facts = [("Modules compiled", f"{s['done']:,} of {s['modules']:,}"), ("Share of source text", f"{share:.1%}"), *facts,
                 ("Rough time left", duration(s["seconds_left"]) if s["seconds_left"] else "too early to say")]
    if s["samples"]:
        last = s["samples"][-1]
        facts += [("Largest single process so far", size(max(p["largest_rss"] for p in s["samples"]))),
                  ("Free memory", size(last["free_memory"])), ("Free disk", size(last["free_disk"]))]
    if s["freed_bytes"]:
        facts.append(("Setup files removed", size(s["freed_bytes"])))
    out = [f"<h2>Running now: {title}</h2>", bar,
           '<div class="facts">' + "".join(f'<div><span class="soft"><small>{k}</small></span><b>{v}</b></div>' for k, v in facts) + "</div>"]
    if s["problems"]:
        out.append("<h2 class=fail>Errors so far</h2><pre>" + e("\n".join(s["problems"])) + "</pre>")
    charts = [("largest_rss", "Largest single process", 1e9, "GB"), ("free_memory", "Free memory on this machine", 1e9, "GB")]
    if s["modules"]:
        charts.insert(0, ("done", "Modules compiled", 1, "modules"))
    if len(s["samples"]) > 1:
        out.append('<div class="charts">' + "".join(
            f'<figure data-key="{k}" data-scale="{c}" data-unit="{u}"><figcaption>{t}: <output></output></figcaption><svg role="img" aria-label="{t} over time"></svg></figure>'
            for k, t, c, u in charts) + "</div>")
        out.append('<script type="application/json" id="samples">' + json.dumps(s["samples"]) + f"</script><script>{SCRIPT}</script>")
    tables = [f"<div><h2>{heading}</h2><table>" + "".join(
                  f"<tr><td class=d>{e(m)}<td class=n>{show(v)}" for m, v in items[:5]) + "</table></div>"
              for heading, items, show in (("Slowest modules", s["slowest"], duration),
                                           ("Modules using the most memory", s["largest"], size)) if items]
    out.append('<div class="charts">' + "".join(tables) + "</div>")
    return "".join(out) + f'<p class="soft"><small>Updated {s["updated"]}. This page reloads by itself.</small></p>'


def html_report(project, rows, base, status=None):
    e, level = html.escape, project.level(rows)
    out = ["<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport content='width=device-width'>",
           "<meta http-equiv=refresh content=15>" if status else "",
           f"<title>Verification: {e(project.config['title'])}</title><style>{STYLE}</style>",
           f"<h1>{e(project.config['title'])}</h1><p>{e(project.config['claim'])}</p>",
           f"<p class=level>Status: {e(level['label'])}</p><p>{e(level['summary'])}</p>"]
    if left := still_open(rows):
        out.append(f"<p><b>Still open:</b> {e(', '.join(left))}.</p>")
    if status:
        out.append(live_section(project, status))
    out.append(f"<h2>Checks</h2><div class=scroll><table><tr><th>Check<th>Result<th>Detail<th>Time<th>{PEAK}<th>{TOTAL}<th>Finished (UTC)<th>Log")
    for t in table(rows, base):
        link = f'<a href="{e(t["log"])}">{link_name(t["log"])}</a>' if t["log"] else ""
        out.append(f'<tr><td>{e(t["title"])}<br><small class=soft>{e(t["shows"])}</small><td class="n {t["state"].replace(" ", "-")}">{t["mark"]}'
                   f'<td class=d><small>{e(t["detail"])}</small><td class=n>{t["time"]}<td class=n>{t["peak"]}<td class=n>{t["total"]}<td class=n>{t["finished"]}<td>{link}')
    out.append("</table></div>")
    if found := machines(rows):
        out.append("<h2>Machines</h2>" + "".join(f"<p>{e(t)} <span class=soft>Checks: {e(', '.join(i))}.</span></p>" for t, i in found.items()))
    out.append("<h2>Reading this table</h2>" + "".join(f"<p class=soft>{e(n)}</p>" for n in NOTES))
    return "".join(out) + "</html>\n"


def replace(path, text):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text)
    tmp.replace(path)


def live(project, status):
    if not hasattr(project, "rows"):  # Hashing the sources at every sample would be wasteful.
        project.rows = project.results()
    replace(project.runs / "status.json", json.dumps(status) + "\n")
    replace(project.runs / "index.html", html_report(project, project.rows, project.runs, status))


def report(project):
    project.rows = project.results()
    (project.runs / "status.json").unlink(missing_ok=True)
    replace(project.runs / "index.html", html_report(project, project.rows, project.runs))
