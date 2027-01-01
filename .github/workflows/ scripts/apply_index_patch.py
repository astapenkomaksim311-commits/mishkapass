from pathlib import Path
import re
import sys

START_MARK = "<!-- @GHA_PATCH:START -->"
END_MARK = "<!-- @GHA_PATCH:END -->"

PATCH_BLOCK = f"""{START_MARK}
<style id="gha-unified-patch">
svg,
svg *,
.v864-i,
.v864-s,
.cs86-ic,
.cs86-st,
.ps917-neon-star,
.ava,
.ava::before,
.ava::after,
.ava .em,
.v7-gift-float,
#v827-emoji,
#w842-ptr,
#v827-arc,
#u18-halo,
#u18-scan,
#u19-counter,
#w45-orbit,
#w45-glint,
#w25-halo,
.q30-hero,
.q30-card,
.q30-fin,
.q30-bar > i,
.q30-bar-all > i,
.g32-hero,
.g32-card,
.g32-media,
.g32-pop-card,
.tu52-hero,
.tu52-bar > i,
.wd53-hero,
.pr54-hero,
.v960-hero,
.v960-pass,
#v850-cases .v850-box-stage,
#ar-panel,
#ar-total,
#tw-tower,
#v900-arena {{
  filter: none !important;
  -webkit-filter: none !important;
  animation: none !important;
  will-change: auto !important;
}}

.modal,
.v6-modal,
.p5-modal,
.a5-glass,
#v827-top,
#v850-top,
#v900-top,
#c8-fair-pop,
.g32-pop,
#ar-res,
#ar-panel .ar-amt,
#tw-ladder,
#tw-hist,
#v850-more,
#w842-more,
.tu52-card,
.wd53-card,
.pr54-card,
#v7-lb .v6-box,
#v7-ref .v6-box,
#v7-settings .v6-box,
#v6-menu-root .v960-tile,
#v6-menu-root .v960-fbtn {{
  backdrop-filter: none !important;
  -webkit-backdrop-filter: none !important;
}}

button,
.btn,
.card-btn,
.a5-btn,
.v6-act,
.v6-tab,
.v960-game,
.v960-tile,
.v960-pass,
.v960-fbtn,
.v960-chip,
.v960-bal,
.v960-adm,
.g32-buy,
.q30-go,
.q30-btn,
.tu52-pay,
.tu52-chip,
.tu52-sbtn,
.wd53-cta,
.wd53-chip,
.wd53-sbtn,
.pr54-cta,
.v827-tab,
.v827-ib,
.v828-chip,
.v829-fbtn,
.v831-tbtn,
.v850-cbtn,
.v900-btn,
.c8-mini,
.c8-tab,
.ar-chip,
.tw-chip,
#c8-cta,
#ar-action,
#tw-start,
#tw-cash,
#v827-roll,
#v850-open,
#v900-go,
#v840-w-btn,
#bet-submit,
#ar-res-close {{
  background-image: none !important;
  box-shadow: none !important;
  text-shadow: none !important;
  animation: none !important;
  transition: opacity 0.14s ease, transform 0.14s ease !important;
  pointer-events: auto !important;
  min-width: 0 !important;
  min-height: 44px !important;
  height: 44px !important;
  padding: 0 12px !important;
  border-radius: 12px !important;
  display: inline-flex !important;
  align-items: center !important;
  justify-content: center !important;
  gap: 6px !important;
  line-height: 1.15 !important;
  box-sizing: border-box !important;
}}

button::after,
.btn::after,
#v827-roll::after,
#ar-action::after,
#v850-open::after,
#tw-start::after,
#tw-cash::after,
#v840-w-btn::after,
#v7-pass-body .v6-act::after,
#v900-go::after,
#v6-menu-root .v960-pass::after,
.wd53-cta::after,
.pr54-cta::after,
.g32-buy::after,
.q30-go::after,
.tu52-pay::after {{
  display: none !important;
  content: none !important;
  animation: none !important;
}}

.btn,
.v6-act,
.q30-go,
#c8-cta,
#ar-action,
#v827-roll,
#v900-go,
.g32-buy {{
  background-color: #2563eb !important;
  color: #ffffff !important;
  border: 1px solid #3b82f6 !important;
}}

.btn-stars,
.v6-act.gold,
.p5-btn-pass,
.v960-pass,
.v960-bal,
.v960-adm,
.tu52-pay,
#tw-cash,
#v840-w-btn,
#c8-cta.cash {{
  background-color: #d97706 !important;
  color: #111827 !important;
  border: 1px solid #f59e0b !important;
}}

.btn-purple,
.v6-act.violet,
.p5-btn-cases,
#v850-open {{
  background-color: #7c3aed !important;
  color: #ffffff !important;
  border: 1px solid #8b5cf6 !important;
}}

.btn-red,
.v6-act.red,
.wd53-cta,
#ar-action.cancel,
#c8-cta.queued {{
  background-color: #dc2626 !important;
  color: #ffffff !important;
  border: 1px solid #ef4444 !important;
}}

.btn-dark2,
.v6-act.dark,
.v6-tab,
.v960-tile,
.v960-fbtn,
.v960-chip,
.c8-mini,
.c8-tab,
.ar-chip,
.tw-chip,
.tu52-chip,
.tu52-sbtn,
.wd53-chip,
.wd53-sbtn,
.v827-tab,
.v827-ib,
.v828-chip,
.v829-fbtn,
.v831-tbtn,
.v850-cbtn,
.v900-btn,
.q30-btn,
#c8-cta.wait,
#ar-action.cool {{
  background-color: #1e293b !important;
  color: #f8fafc !important;
  border: 1px solid #334155 !important;
}}

.btn-green,
.p5-btn-upg,
.v6-tab.on,
.v827-tab.is-active,
.v850-cbtn.on,
.v900-btn.on,
.q30-btn.on {{
  background-color: #059669 !important;
  color: #ffffff !important;
  border: 1px solid #10b981 !important;
}}

.btn-teal {{
  background-color: #0d9488 !important;
  color: #ffffff !important;
  border: 1px solid #14b8a6 !important;
}}

.btn-arena,
.v960-game.g-arena {{
  background-color: #be123c !important;
  color: #ffffff !important;
  border: 1px solid #e11d48 !important;
}}

.btn-runner,
.v960-game.g-run {{
  background-color: #1d4ed8 !important;
  color: #ffffff !important;
  border: 1px solid #2563eb !important;
}}

.btn-crash,
.v960-game.g-crash {{
  background-color: #047857 !important;
  color: #ffffff !important;
  border: 1px solid #059669 !important;
}}

.btn-tower,
.v960-game.g-tower,
#tw-start {{
  background-color: #6d28d9 !important;
  color: #ffffff !important;
  border: 1px solid #7c3aed !important;
}}

.pr54-cta {{
  background-color: #db2777 !important;
  color: #ffffff !important;
  border: 1px solid #ec4899 !important;
}}

#v6-menu-root .v960-game,
#v6-menu-root .v960-tile,
#v6-menu-root .v960-pass {{
  height: auto !important;
  min-height: 56px !important;
  padding: 10px !important;
}}

#avatars,
#stats {{
  pointer-events: auto !important;
}}

.modal,
#menu,
#crash-screen,
#tower-screen,
#arena-screen,
#v827-body,
#v850-body,
#v900-body {{
  overflow-y: auto !important;
  touch-action: pan-y !important;
  -webkit-overflow-scrolling: touch !important;
  padding-bottom: calc(24px + env(safe-area-inset-bottom)) !important;
}}

.close-modal {{
  top: calc(12px + env(safe-area-inset-top)) !important;
  right: 12px !important;
  z-index: 10001 !important;
}}

#toast {{
  z-index: 10005 !important;
}}

@media (max-width: 360px) {{
  button,
  .btn,
  .card-btn,
  .v6-act,
  .v960-fbtn,
  .v960-chip,
  .v960-bal {{
    font-size: 12px !important;
    padding: 0 8px !important;
  }}
}}
</style>
{END_MARK}"""


def main() -> int:
    target = Path(sys.argv[1] if len(sys.argv) > 1 else "index.html")
    if not target.is_file():
        print(f"File not found: {target}", file=sys.stderr)
        return 1

    text = target.read_text(encoding="utf-8")

    # 1. Закрыть renderTowerActive() перед renderTowerHist()
    tower_pattern = re.compile(
        r"(const info=\$\('tw-info'\);if\(info\)info\.innerText=twGame\.floor>0\?`Этаж \$\{twGame\.floor\}/9 пройден · след\. x\$\{TOWER_MULTS\[twGame\.floor\]\.toFixed\(2\)\}`:'Выбери дверь на 1-м этаже')\s*\n(function renderTowerHist\(\))",
    )
    text = tower_pattern.sub(r"\1}\n\2", text, count=1)

    # 2. Объявить st в activatePromo()
    promo_broken = (
        'window.renderPromo();\n'
        '        if (st) { prMsg = ""; st.className = ""; st.innerHTML ='
    )
    promo_fixed = (
        'window.renderPromo();\n'
        '        const st = document.getElementById("promo-status");\n'
        '        if (st) { prMsg = ""; st.className = ""; st.innerHTML ='
    )
    if promo_broken in text:
        text = text.replace(promo_broken, promo_fixed, 1)

    # 3. Убрать принудительное скрытие #avatars и #stats
    text = text.replace(
        "button[data-mode='avatars'],button[data-mode='stats'],#avatars,#stats{display:none!important}",
        "",
    )

    # 4. Идемпотентно вставить или обновить единый CSS-патч перед </head>
    block_re = re.compile(
        re.escape(START_MARK) + r".*?" + re.escape(END_MARK),
        flags=re.DOTALL,
    )
    if block_re.search(text):
        text = block_re.sub(PATCH_BLOCK, text, count=1)
    elif "</head>" in text:
        text = text.replace("</head>", PATCH_BLOCK + "\n</head>", 1)
    else:
        print("Missing </head> tag", file=sys.stderr)
        return 1

    target.write_text(text, encoding="utf-8")
    print(f"Patched {target}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
