window.MathJax = {
  startup: { typeset: false },
  tex: { packages: {'[+]': ['boldsymbol']}, inlineMath: [['$', '$']], macros: { bm: ['\\boldsymbol{#1}', 1], E: '\\mathbb{E}', R: '\\mathbb{R}' } },
  svg: { fontCache: 'local' },
  options: { enableMenu: false }
};