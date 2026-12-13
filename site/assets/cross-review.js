(() => {
  "use strict";

  const root = document.getElementById("cross-review");
  const embedded = JSON.parse(document.getElementById("cross-data").textContent);
  const portable = embedded.portable || location.protocol === "file:";
  const [language, duplicateLanguage] = new URLSearchParams(location.search).getAll("lang");
  const overrideLanguage = portable && duplicateLanguage === undefined && (language === "en" || language === "zh");
  const en = overrideLanguage ? language === "en" : document.documentElement.lang.startsWith("en");
  const t = (zh, english) => en ? english : zh;
  if (portable) {
    document.documentElement.lang = t("zh-CN", "en");
    document.title = t("交叉复核工作台", "Cross-review workspace") + " · LEAN-CHINA-LAW";
  }
  const indexURL = (en ? "../" : "") + "cross-review-index.json";
  const repo = "https://github.com/lean-cn-law/lean-cn-law/";
  const defaultSource = "lean-cn-law/lean-cn-law@main";
  const sourcePattern = /^([a-z0-9]+(?:-[a-z0-9]+)*)\/([a-z0-9_.-]{1,100})@([a-f0-9]{40})$/i;
  const sourceMatch = portable && typeof embedded.source === "string" ? sourcePattern.exec(embedded.source) : null;
  const override = sourceMatch && sourceMatch[0] === embedded.source && sourceMatch[1].length <= 39 &&
    sourceMatch[2] !== "." && sourceMatch[2] !== "..";
  const invalidSource = portable && embedded.source !== undefined && !override;
  const source = override ? sourceMatch[1] + "/" + sourceMatch[2] + "@" + sourceMatch[3].toLowerCase() : defaultSource;
  const raw = "https://raw.githubusercontent.com/" + source.replace("@", "/") + "/docs/review/cross-review/";
  const slug = /^[a-z0-9]+(?:-[a-z0-9]+)*(?![\s\S])/;
  const hash = /^[a-f0-9]{64}$/;
  const esc = value => String(value ?? "").replace(/[&<>"']/g, ch =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[ch]);
  const icon = (path, size = 20) => '<svg aria-hidden="true" width="' + size + '" height="' + size +
    '" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round">' +
    path + "</svg>";
  const icons = {
    scale: icon('<path d="M12 2v19M6 22h12M3 5h18M4 5l-3 9h6L4 5Zm16 0-3 9h6l-3-9ZM1 14a3 3 0 0 0 6 0m10 0a3 3 0 0 0 6 0"/><circle cx="12" cy="3" r="1" fill="currentColor"/>', 46),
    refresh: icon('<path d="M21 5v5h-5M3 19v-5h5m12-4a8 8 0 0 0-14-4l-2 2m0 6a8 8 0 0 0 14 4l2-2"/>'),
    download: icon('<path d="M12 3v12m-5-5 5 5 5-5M3 16v5h18v-5"/>'),
    world: icon('<circle cx="12" cy="12" r="9"/><path d="M3 12h18M5.5 6.5h13m-13 11h13"/><ellipse cx="12" cy="12" rx="4" ry="9"/>'),
    previous: icon('<path d="m14 6-6 6 6 6"/>', 17),
    next: icon('<path d="m10 6 6 6-6 6"/>', 17),
    down: icon('<path d="m5 9 7 7 7-7"/>', 17),
    branch: icon('<path d="m12 6 7 12M12 6 5 18"/><circle cx="12" cy="5" r="2" fill="currentColor"/><circle cx="4" cy="19" r="2" fill="currentColor"/><circle cx="20" cy="19" r="2" fill="currentColor"/>', 27)
  };
  const labels = {
    yes: t("原文支持", "Text supports"),
    no: t("原文不支持", "Text does not support"),
    depends: t("取决于具体条件", "Depends on the facts"),
    unknown: t("材料不足", "Insufficient evidence"),
    duty: t("义务与相应责任", "Duty and corresponding liability"),
    exception: t("一般规定与例外", "General rule and exception"),
    separate: t("适用情形不同", "Different situations"),
    compatible: t("可以同时遵守", "Compatible duties"),
    priority: t("有明确的优先规定", "Explicit priority rule"),
    conflict: t("同一情形下疑似冲突", "Possible conflict in the same situation"),
    model: t("摘录或理解有误", "Incorrect excerpt or interpretation")
  };
  const modelFields = [
    ["reason", t("理由", "Reason")],
    ["premises", t("适用前提", "Premises")],
    ["arguments", t("论据", "Arguments")],
    ["objections", t("异议", "Objections")],
    ["counterexamples", t("反例", "Counterexamples")],
    ["open_questions", t("待核问题", "Open questions")],
    ["sources", t("来源", "Sources")]
  ];
  const filters = [
    ["all", t("全部", "All")],
    ["split", t("分歧", "Disputed")],
    ["unreviewed", t("未评论", "Unreviewed")]
  ];
  const button = (id, label, glyph = "") => '<button type="button" id="' + id + '">' + glyph + '<span>' +
    label + '</span></button>';
  const byID = id => document.getElementById(id);
  const languageLink = portable ? t("?lang=en", "?lang=zh") : (en ? "../" : "en/") + "cross-review.html";
  const reviewLink = (portable ? "https://lean-cn-law.com/" + (en ? "en/" : "") : "") + "review.html";

  root.innerHTML =
    '<header class="cr-header"><div class="cr-brand">' + icons.scale +
    '<span lang="en">Lean CN Law</span><h1>' + t("交叉复核", "Cross-review") + '</h1></div><div class="cr-tools">' +
    button("cr-refresh", t("刷新结果", "Refresh results"), icons.refresh) +
    button("cr-export", t("导出评论", "Export comments"), icons.download) +
    '<a id="cr-language" href="' + languageLink + '" lang="' + (en ? "zh-CN" : "en") + '">' + icons.world +
    (en ? "中文" : "EN") + '</a></div><nav class="cr-mobile-nav" aria-label="' + t("工作台导航", "Workspace navigation") +
    '"><a href="#cr-list-title" data-jump="cr-list-title">' + t("复核清单", "Review queue") +
    '</a><a href="#cr-title" data-jump="cr-title">' + t("当前题目", "Current question") +
    '</a><a href="#comments" data-jump="comments">' + t("评论区", "Comments") + '</a></nav></header>' +
    '<p class="cr-notice" id="cr-notice" role="status" hidden></p>' +
    '<div class="cr-grid"><aside class="cr-list" tabindex="0" aria-labelledby="cr-list-title"><h2 id="cr-list-title" tabindex="-1">' +
    t("复核清单", "Review queue") + '</h2><select id="cr-batch" aria-label="' + t("批次", "Batch") + '"></select>' +
    '<div id="cr-progress"></div><div class="cr-filters" aria-label="' + t("清单筛选", "Queue filters") + '">' +
    filters.map(([id, label]) => button("cr-filter-" + id, label)).join("") +
    '</div><nav id="cr-list" aria-labelledby="cr-list-title"></nav></aside>' +
    '<main id="cr-main"><div id="cr-content"></div></main>' +
    '<aside id="comments" tabindex="-1" hidden></aside></div>';
  byID("cr-refresh").title = source;
  const modelIndex = new WeakMap();

  let catalogue = normalize(embedded);
  let current = null;
  let filter = "all";
  let indexNotice = "";
  let pinnedNotice = "";
  let refreshCount = 0;
  let verified = new Map();
  let requests = new Map();
  const comments = window.CrossComments({ en, onChange: renderList });

  function normalize(data) {
    if (!Array.isArray(data?.batches) || !Array.isArray(data?.stale)) throw new Error("Invalid index");
    return {
      batches: data.batches.filter(b => typeof b.id === "string" && b.id.length <= 48 && slug.test(b.id) &&
        typeof b.sha256 === "string" && hash.test(b.sha256) && Array.isArray(b.questions) &&
        b.questions.length && Array.isArray(b.replay?.participants) && Array.isArray(b.replay?.annotations)),
      stale: data.stale
    };
  }

  function notices(...messages) {
    const notice = byID("cr-notice");
    notice.textContent = messages.filter(Boolean).join(" ");
    notice.hidden = !notice.textContent;
  }

  function versionKey(batch) {
    return batch.id + "/" + batch.sha256;
  }

  function batchName(batch) {
    const name = batch.id === "demo-labor" ? t("劳动合同法", "Labor Contract Law") : batch.id;
    return name + (batch.demo || batch.id.startsWith("demo-") ? t(" · 模拟示例", " · Simulated example") : "");
  }

  function shortTitle(question) {
    return question.title || question.headline || question.id;
  }

  function judgement(question, row) {
    return labels[row.assessment] || question.choices?.[row.assessment] || row.assessment;
  }

  function dataBadge(assessment) {
    if (["yes", "duty", "exception", "separate", "compatible", "priority"].includes(assessment)) return "green";
    if (["no", "conflict", "model"].includes(assessment)) return "red";
    return "amber";
  }

  function modelRows(batch, question) {
    let byQuestion = modelIndex.get(batch.replay);
    if (!byQuestion) {
      byQuestion = new Map();
      for (const row of batch.replay.annotations) {
        if (!byQuestion.has(row.id)) byQuestion.set(row.id, new Map());
        byQuestion.get(row.id).set(row.participant, row);
      }
      modelIndex.set(batch.replay, byQuestion);
    }
    const byParticipant = byQuestion.get(question.id);
    return batch.replay.participants.map(participant => byParticipant?.get(participant))
      .filter(row => row?.key === question.key);
  }

  function status(rows) {
    if (new Set(rows.map(row => row.assessment)).size > 1) return "split";
    if (rows.some(row => row.objections?.length || row.counterexamples?.length)) return "pending";
    if (!rows.length || rows.some(row => row.assessment === "unknown" || row.open_questions?.length ||
        !row.sources?.length)) return "missing";
    return "agree";
  }

  const statusText = {
    split: t("有分歧", "Disputed"),
    pending: t("有待核事项", "Issues to check"),
    missing: t("待补证", "Evidence needed"),
    agree: t("意见一致", "Agreement")
  };

  function dot(color) {
    return '<span class="cr-dot cr-' + color + '" aria-hidden="true"></span>';
  }

  function queue(batch) {
    return batch.questions.map((question, index) => ({ question, index,
      state: status(modelRows(batch, question)), reviewed: comments.has(batch, question) }));
  }

  function visible(rows) {
    return rows.filter(row => filter === "all" || (filter === "split" ? row.state === "split" : !row.reviewed));
  }

  function renderList() {
    const batch = current?.batch;
    const rows = batch ? queue(batch) : [];
    const count = rows.filter(row => row.reviewed).length;
    byID("cr-batch").innerHTML = (batch ? "" : '<option disabled selected>' +
      t("选择批次", "Choose a batch") + '</option>') + catalogue.batches.map(item =>
      '<option value="' + esc(item.id) + '"' + (item.id === batch?.id ? " selected" : "") + '>' +
      esc(batchName(item)) + '</option>').join("");
    byID("cr-batch").disabled = !catalogue.batches.length;
    byID("cr-progress").innerHTML = batch
      ? '<label for="cr-progress-bar">' + t("已评论", "Reviewed") + ' ' + count + ' / ' + rows.length +
        '</label><progress id="cr-progress-bar" max="' + rows.length + '" value="' + count + '"></progress>'
      : "";
    filters.forEach(([id]) => byID("cr-filter-" + id).setAttribute("aria-pressed", String(filter === id)));
    const shown = visible(rows);
    byID("cr-list").innerHTML = shown.map(row => {
      const active = row.question.id === current?.question.id;
      return '<button type="button" class="cr-question" data-question="' + esc(row.question.id) + '"' +
        (active ? ' aria-current="true"' : "") + '><span class="cr-number">' +
        String(row.index + 1).padStart(2, "0") + '</span><span><strong>' + esc(shortTitle(row.question)) +
        '</strong><span class="cr-question-status">' + dot(row.state === "agree" ? "green" : "amber") +
        statusText[row.state] + (row.reviewed ? ' · ' + t("已评论", "Reviewed") : "") +
        '</span></span></button>';
    }).join("") || (batch ? '<p class="cr-empty">' + t("没有符合筛选的题目。", "No questions match this filter.") + '</p>' : "");

    if (current) {
      const active = shown.findIndex(row => row.question.id === current.question.id);
      byID("cr-prev").disabled = active <= 0;
      byID("cr-next").disabled = !shown.length || active === shown.length - 1;
    }
  }

  function getRoute() {
    const params = new URLSearchParams(location.hash.slice(1));
    return { batch: params.get("batch"), question: params.get("q"), sha: params.get("v") };
  }

  function shareHash(batch, question) {
    return "#" + new URLSearchParams({ batch: batch.id, q: question.id, v: batch.sha256 });
  }

  function select(batch, question = batch.questions[0]) {
    const share = shareHash(batch, question);
    if (location.hash !== share) history.pushState(null, "", share);
    route();
  }

  function route() {
    const requested = getRoute();
    const batch = requested.batch ? catalogue.batches.find(item => item.id === requested.batch) : catalogue.batches[0];
    const question = requested.question && batch ? batch.questions.find(item => item.id === requested.question) :
      batch?.questions[0];
    const old = current;
    pinnedNotice = "";

    if (!batch || requested.sha !== null && requested.sha !== batch.sha256 || !question) {
      current = null;
      if (requested.batch && catalogue.stale.includes(requested.batch)) {
        pinnedNotice = t("所选批次已失效。请回原题核对当前依据。", "The requested batch is stale. Check the original question for current evidence.");
      } else if (batch && requested.sha !== null && requested.sha !== batch.sha256) {
        pinnedNotice = t("所选结果版本当前不可用。请选择批次，或明确打开其当前版本。",
          "The requested result version is unavailable. Select a batch or explicitly open its current version.");
      } else if (requested.batch || requested.question || requested.sha !== null) {
        pinnedNotice = t("找不到链接指定的批次或题目。", "The linked batch or question could not be found.");
      } else {
        pinnedNotice = t("暂无可用批次。", "No batches are available.");
      }
      byID("cr-content").innerHTML = '<div class="cr-empty"><h2>' + esc(pinnedNotice) + '</h2>' +
        (batch ? button("cr-open-current", t("打开当前版本", "Open current version")) : "") +
        '<p><a href="' + reviewLink + '">' + t("返回按问题复核", "Back to Review Provisions by Question") + '</a></p></div>';
      if (batch) byID("cr-open-current").onclick = () => select(batch, question || batch.questions[0]);
      byID("comments").hidden = true;
    } else {
      current = { batch, question };
      if (location.hash !== shareHash(batch, question)) history.replaceState(null, "", shareHash(batch, question));
      const changed = !old || versionKey(old.batch) !== versionKey(batch) || old.question.id !== question.id;
      if (changed) {
        if (old && old.batch.id !== batch.id) filter = "all";
        renderQuestion(batch, question);
        byID("comments").hidden = false;
        comments.mount(byID("comments"), batch, question);
      }
      if (!portable) verify(batch);
    }
    byID("cr-language").href = languageLink + location.hash;
    renderList();
    updateNotice();
  }

  function safeLink(href, label) {
    // All destinations are constructed from fixed site paths or the official repository.
    return '<a href="' + esc(href) + '" target="_blank" rel="noopener noreferrer">' + label + ' ↗</a>';
  }

  function fieldValue(value, empty = "") {
    if (Array.isArray(value)) {
      return value.length ? '<ul>' + value.map(part => '<li>' + esc(part) + '</li>').join("") + '</ul>' : empty;
    }
    return value ? esc(value) : empty;
  }

  function fieldsMarkup(data) {
    return data.filter(([, value]) => Array.isArray(value) ? value.length : value).map(([label, value]) =>
      '<div><dt>' + esc(label) + '</dt><dd>' + fieldValue(value) + '</dd></div>').join("");
  }

  function modelDetails(row) {
    return [
      [t("模型", "Model"), row.model], [t("模型快照", "Model snapshot"), row.model_snapshot],
      [t("提示版本", "Prompt version"), row.prompt_version]
    ];
  }

  function commentButton(row) {
    return '<button type="button" class="cr-comment-opinion" data-comment-participant="' + esc(row.participant) +
      '">' + t("评论此意见", "Comment on this opinion") + '</button>';
  }

  function commentOnOpinion(participant) {
    const target = byID("review-comment-target");
    const verdict = byID("review-comment-verdict");
    const value = "participant:" + participant;
    if (!target || !verdict || !Array.from(target.options).some(option => option.value === value)) return;
    if (target.value !== value) {
      target.value = value;
      target.dispatchEvent(new Event("change", { bubbles: true }));
    }
    verdict.focus();
  }

  function modelCard(row, index, question) {
    const glyph = String.fromCharCode(65 + index);
    const model = t("模型 ", "Model ") + (index < 26 ? glyph : String(index + 1));
    return '<details class="cr-model"' + (index ? "" : " open") + '><summary><span class="cr-model-mark cr-mark-' +
      index % 3 + '" aria-hidden="true">' + (index < 26 ? glyph : String(index + 1)) + '</span><strong>' +
      model + '</strong><span class="cr-model-role">' + esc(row.role) + '</span><span class="cr-model-judgement">' +
      dot(dataBadge(row.assessment)) + esc(judgement(question, row)) + '</span><span class="cr-chevron">' + icons.down +
      '</span></summary><dl class="cr-model-fields">' +
      fieldsMarkup(modelFields.map(([key, label]) => [label, row[key]])) +
      '</dl><div class="cr-model-actions"><details class="cr-model-meta"><summary>' +
      t("模型与提示版本", "Model and prompt version") + '</summary>' +
      '<dl class="cr-model-fields">' + fieldsMarkup([
        [t("参与者", "Participant"), row.participant], ...modelDetails(row).map(([label, value]) =>
          [label, value || t("未注明", "Unspecified")])
      ]) + '</dl></details>' + commentButton(row) + '</div></details>';
  }

  function setupComparison(rows, question) {
    const toggle = byID("cr-toggle-comparison");
    if (!toggle) return;
    const comparison = byID("cr-comparison");
    const list = byID("cr-model-list");
    const expand = byID("cr-toggle-models");
    const second = rows.find(row => row.assessment !== rows[0].assessment) || rows[1];
    const selected = [rows[0], second];
    const byParticipant = new Map(rows.map(row => [row.participant, row]));

    function renderComparison() {
      const rowFields = selected.map(row => [
        ...modelFields.map(([key, label]) => [label, row[key]]), ...modelDetails(row)
      ]);
      for (let column = 0; column < selected.length; column++) {
        const row = selected[column];
        byID("cr-compare-select-" + column).value = row.participant;
        byID("cr-compare-opinion-" + column).innerHTML = '<strong>' + esc(row.model) +
          '</strong><span class="cr-compare-judgement">' + dot(dataBadge(row.assessment)) +
          esc(judgement(question, row)) + '</span>' + commentButton(row);
      }
      byID("cr-compare-fields").innerHTML = rowFields[0].map(([label], index) =>
        '<div class="cr-compare-row" role="row"><strong class="cr-compare-field" role="rowheader">' + esc(label) +
        '</strong>' + selected.map((row, column) => '<div class="cr-compare-cell" role="cell">' +
          '<strong class="cr-compare-mobile-name" aria-hidden="true">' + esc(row.participant) + '</strong>' +
          fieldValue(rowFields[column][index][1], '<span class="cr-compare-empty">—</span>') + '</div>').join("") +
        '</div>').join("");
    }

    toggle.onclick = () => {
      const opening = comparison.hidden;
      if (opening && !comparison.firstElementChild) {
        const options = rows.map(row => '<option value="' + esc(row.participant) + '">' +
          esc(row.participant) + ' · ' + esc(row.role) + '</option>').join("");
        comparison.innerHTML = '<div class="cr-compare-row cr-compare-head" role="row">' +
          '<strong class="cr-compare-field" role="columnheader">' + t("字段", "Field") + '</strong>' +
          [t("第一份意见", "First opinion"), t("第二份意见", "Second opinion")].map((label, column) =>
            '<div class="cr-compare-cell" role="columnheader"><label for="cr-compare-select-' + column + '">' + label +
            '</label><select id="cr-compare-select-' + column + '">' + options + '</select>' +
            '<div class="cr-compare-opinion" id="cr-compare-opinion-' + column + '"></div></div>').join("") +
          '</div><div id="cr-compare-fields" role="rowgroup"></div>';
        selected.forEach((_, column) => {
          byID("cr-compare-select-" + column).onchange = event => {
            const next = byParticipant.get(event.target.value);
            if (!next) return;
            if (next === selected[1 - column]) selected[1 - column] = selected[column];
            selected[column] = next;
            renderComparison();
          };
        });
        renderComparison();
      }
      comparison.hidden = !opening;
      list.hidden = opening;
      expand.hidden = opening;
      toggle.setAttribute("aria-expanded", String(opening));
      toggle.querySelector("span").textContent = opening ? t("返回列表", "Back to list") : t("并排对照", "Compare opinions");
    };
  }

  function assessmentSummary(rows, question) {
    const state = status(rows);
    const counts = new Map();
    const concerns = [];
    rows.forEach(row => counts.set(row.assessment, (counts.get(row.assessment) || 0) + 1));
    const selected = Array.from(counts, ([assessment, count]) =>
      count + t(" 份", " × ") + judgement(question, { assessment })).join(" · ");
    const judgementSplit = counts.size > 1;
    if (rows.some(row => row.objections?.length)) concerns.push(t("异议", "Objections"));
    if (rows.some(row => row.counterexamples?.length)) concerns.push(t("待核反例", "Counterexamples to check"));
    if (rows.some(row => row.open_questions?.length)) concerns.push(t("未决问题", "Open questions"));
    if (rows.some(row => !row.sources?.length)) concerns.push(t("有意见缺少来源", "Missing sources"));
    return '<section class="cr-summary cr-summary-' + state + '"><strong>' + icons.branch +
      (judgementSplit ? t("判断不一致", "Judgments differ") : statusText[state]) +
      '</strong><div>' + esc(selected || t("暂无模型意见", "No model annotations")) +
      (concerns.length ? '<small>' + esc(concerns.join(" · ")) + '</small>' : "") + '</div></section>';
  }

  function provisions(question) {
    const quote = value => value ? '<blockquote lang="zh-CN">' + esc(value) + '</blockquote>' : "";
    if (!question.sides) return quote(question.quote);
    return '<div class="cr-sides">' + question.sides.map(side => '<article><h3>' + esc(side.label) + '</h3>' +
      quote(side.quote) + '</article>').join("") + '</div>';
  }

  function renderQuestion(batch, question) {
    const rows = modelRows(batch, question);
    const title = shortTitle(question);
    const section = /^(.*?条)(第.+)$/.exec(title);
    const demo = batch.demo || batch.id.startsWith("demo-");
    const claim = question.sides ? question.actor : question.headline;
    let claimLabel = t("待核主张", "Claim for review");
    if (question.sides) claimLabel = t("规范涉及主体", "Regulated actor");
    else if (question.group === "references") claimLabel = t("待核引用", "Reference for review");
    const context = fieldsMarkup([
      [t("现有说明", "Existing notes"), question.summary], [t("具体情形", "Example"), question.example],
      [t("既有异议", "Existing objections"), question.objection]
    ]);
    const citation = '<div class="cr-citation">' +
      safeLink(reviewLink + "#" + encodeURIComponent(question.id), t("原题与证据", "Question and evidence")) +
      (question.date ? '<span>' + t("所列版本施行日 ", "Listed edition effective ") + esc(question.date) + '</span>' : "") +
      '</div>';
    const original = question.sides ? repo + "discussions/1023#discussioncomment-20350745" :
      (/^[1-9]\d*$/.test(question.issue) ? repo + "issues/" + question.issue :
        "https://lean-cn-law.com/review.html#" + encodeURIComponent(question.id));
    byID("cr-content").innerHTML =
      '<div class="cr-question-top"><div><h2 id="cr-title" tabindex="-1" lang="zh-CN">' + esc(section ? section[1] : title) +
      '</h2>' + (section ? '<p class="cr-subtitle" lang="zh-CN">' + esc(section[2]) + '</p>' : '') +
      '</div><nav class="cr-arrows" aria-label="' + t("题目导航", "Question navigation") + '">' +
      button("cr-prev", t("上一题", "Previous"), icons.previous) +
      button("cr-next", t("下一题", "Next"), icons.next) + '</nav></div>' +
      (claim ? '<p class="cr-claim"><strong>' + claimLabel + '</strong> <span lang="zh-CN">' +
        esc(claim) + '</span></p>' : '') + provisions(question) + citation + assessmentSummary(rows, question) +
      '<section id="cr-models" class="cr-models" aria-labelledby="cr-model-title"><div class="cr-model-top">' +
      '<h3 id="cr-model-title">' + t("模型论证", "Model arguments") + '</h3><div class="cr-model-tools">' +
      (rows.length > 1 ? button("cr-toggle-comparison", t("并排对照", "Compare opinions")) : "") +
      (rows.length ? button("cr-toggle-models", t("全部展开", "Expand all"), icons.down) : "") + '</div></div>' +
      '<div id="cr-model-list">' + rows.map((row, i) => modelCard(row, i, question)).join("") + '</div>' +
      '<div id="cr-comparison" role="table" aria-label="' + t("模型意见对照", "Model opinion comparison") +
      '" hidden></div></section>' +
      (context || !demo ? '<section class="cr-case">' +
        (context ? '<details><summary>' + t("示例与现有说明", "Example and existing notes") +
          '</summary><dl class="cr-model-fields" lang="zh-CN">' + context + '</dl></details>' : '') +
        (demo ? "" : safeLink(original, t("原 GitHub 帖", "Original GitHub thread"))) + '</section>' : '') +
      '<div class="cr-version"><span id="cr-source"></span><span>' + t("轮次 ", "Round ") + esc(batch.replay.round) +
      '</span><details><summary>' + t("结果版本", "Result version") + '</summary><code>' + esc(batch.sha256) +
      '</code><div><span>' + t("查询来源 ", "Lookup source ") + '</span><code>' +
      esc(invalidSource ? t("无效配置", "Invalid configuration") : source) + '</code></div></details>' +
      button("cr-share", t("复制本题链接", "Copy question link")) +
      '<span id="cr-share-status" role="status"></span>' +
      '<input id="cr-share-fallback" readonly aria-label="' + t("本题链接", "Question link") + '" hidden></div>';
    byID("cr-prev").onclick = () => step(-1);
    byID("cr-next").onclick = () => step(1);
    const toggle = byID("cr-toggle-models");
    if (toggle) {
      const cards = Array.from(byID("cr-content").querySelectorAll(".cr-model"));
      const updateToggle = () => {
        const allOpen = cards.every(card => card.open);
        toggle.querySelector("span").textContent = allOpen ? t("全部收起", "Collapse all") :
          t("全部展开", "Expand all");
        toggle.setAttribute("aria-expanded", String(allOpen));
      };
      cards.forEach(card => card.addEventListener("toggle", updateToggle));
      toggle.onclick = () => {
        const next = cards.some(card => !card.open);
        cards.forEach(card => { card.open = next; });
        updateToggle();
      };
      updateToggle();
    }
    const comparisonToggle = byID("cr-toggle-comparison");
    if (comparisonToggle) {
      comparisonToggle.setAttribute("aria-controls", "cr-comparison");
      comparisonToggle.setAttribute("aria-expanded", "false");
      setupComparison(rows, question);
    }
    byID("cr-models").onclick = event => {
      const trigger = event.target.closest("[data-comment-participant]");
      if (trigger) commentOnOpinion(trigger.dataset.commentParticipant);
    };
    byID("cr-share").onclick = () => copyLink(batch, question);
  }

  async function copyLink(batch, question) {
    const url = new URL(portable ? "https://lean-cn-law.com/" + (en ? "en/" : "") + "cross-review.html" : location.href);
    url.hash = shareHash(batch, question);
    const feedback = byID("cr-share-status");
    const fallback = byID("cr-share-fallback");
    try {
      await navigator.clipboard.writeText(url.href);
      feedback.textContent = portable ? t("已复制线上链接。该批次和版本发布后可访问。",
        "Online link copied. It opens after this batch and version are published.") : t("已复制", "Copied");
    } catch {
      fallback.hidden = false;
      fallback.value = url.href;
      fallback.select();
      feedback.textContent = portable ? t("请复制选中的线上链接。该批次和版本发布后可访问。",
        "Copy the selected online link. It opens after this batch and version are published.") :
        t("请手动复制选中的链接。", "Copy the selected link.");
    }
  }

  function step(direction) {
    const { batch, question } = current;
    const shown = visible(queue(batch));
    const active = shown.findIndex(row => row.question.id === question.id);
    const next = shown[active + direction];
    if (next) openQuestion(batch, next.question);
  }

  function openQuestion(batch, question) {
    select(batch, question);
    byID("cr-title")?.focus({ preventScroll: true });
    if (matchMedia("(max-width: 760px)").matches) byID("cr-main").scrollIntoView();
  }

  async function response(url) {
    const result = await fetch(url, { cache: "no-store", credentials: "omit", redirect: "error", referrerPolicy: "no-referrer",
      signal: AbortSignal.timeout(8000) });
    if (!result.ok) throw new Error("HTTP " + result.status);
    return result;
  }

  async function digest(bytes) {
    const hashBytes = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
    return Array.from(hashBytes, byte => byte.toString(16).padStart(2, "0")).join("");
  }

  async function remoteBytes(batch, name) {
    return (await response(raw + batch.id + "/" + name)).arrayBuffer();
  }

  async function verify(batch) {
    const key = versionKey(batch);
    if (requests.has(key) || verified.has(key)) return;
    const activeRequests = requests;
    const statuses = verified;
    activeRequests.set(key, true);
    let status;
    let liveReplay;
    try {
      const [replayBytes, questionsBytes] = await Promise.all([
        remoteBytes(batch, "replay.json"), remoteBytes(batch, "questions.jsonl")
      ]);
      const [replaySHA, questionsSHA] = await Promise.all([digest(replayBytes), digest(questionsBytes)]);
      if (replaySHA !== batch.sha256) {
        status = "mismatch";
      } else {
        const replay = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(replayBytes));
        if (questionsSHA !== replay.sha256.questions) {
          status = "questionsMismatch";
        } else {
          liveReplay = replay;
          status = "live";
        }
      }
    } catch (error) {
      status = error.name === "TimeoutError" ? "timeout" :
        error?.message?.startsWith("HTTP ") ? error.message : "offline";
    }
    activeRequests.delete(key);
    statuses.set(key, status);
    if (statuses !== verified) return;
    if (liveReplay) {
      const changed = JSON.stringify(liveReplay) !== JSON.stringify(batch.replay);
      batch.replay = liveReplay;
      if (changed && current?.batch === batch) {
        renderQuestion(batch, current.question);
        renderList();
        comments.mount(byID("comments"), batch, current.question);
      }
    }
    if (current && key === versionKey(current.batch)) updateNotice();
  }

  function updateNotice(exportNotice = "") {
    const batch = current?.batch;
    const verification = batch && verified.get(versionKey(batch));
    const origin = byID("cr-source");
    if (origin) origin.textContent = verification === "live" ? t("题包与回放摘要一致", "Question and replay digests verified") :
      portable ? t("便携快照", "Portable snapshot") : t("打包快照", "Bundled snapshot");
    let sourceNotice = "";
    if (verification === "mismatch") sourceNotice = t("仓库回放文件的摘要与当前版本不符。页面显示固定版本快照。",
      "The repository replay digest differs from this version. This page shows the pinned snapshot.");
    if (verification === "questionsMismatch") sourceNotice = t("仓库题包的摘要与回放记录不符。页面显示固定版本快照。",
      "The repository question digest differs from the replay record. This page shows the pinned snapshot.");
    if (verification === "live" && portable) sourceNotice = t("GitHub 题包和回放均与便携快照版本一致。",
      "Both GitHub files match this portable snapshot.");
    if (verification === "timeout") sourceNotice = t("GitHub 核验超时，当前显示固定版本快照。",
      "GitHub verification timed out. The pinned snapshot is displayed.");
    if (verification?.startsWith("HTTP ")) sourceNotice = t("GitHub 返回 ", "GitHub returned ") + verification +
      t("。当前显示固定版本快照。", ". The pinned snapshot is displayed.");
    if (verification === "offline") sourceNotice = t("无法核验仓库文件，当前显示固定版本快照。",
      "Repository files could not be verified. The pinned snapshot is displayed.");
    notices(pinnedNotice, indexNotice, sourceNotice, exportNotice);
  }

  async function refresh() {
    if (portable) {
      if (invalidSource) {
        indexNotice = t("GitHub 查询来源配置无效。", "Invalid GitHub lookup source.");
        updateNotice();
        return;
      }
      if (!current) return;
      byID("cr-refresh").disabled = true;
      const batch = current.batch;
      const key = versionKey(batch);
      verified.delete(key);
      indexNotice = t("正在通过 GitHub 核验 ", "Verifying via GitHub ") + source + "…";
      updateNotice();
      await verify(batch);
      indexNotice = "";
      byID("cr-refresh").disabled = false;
      updateNotice();
      return;
    }
    const count = ++refreshCount;
    byID("cr-refresh").disabled = true;
    indexNotice = t("正在刷新批次索引…", "Refreshing the batch index…");
    updateNotice();
    try {
      const fresh = normalize(await (await response(indexURL)).json());
      if (count !== refreshCount) return;
      catalogue = fresh;
      indexNotice = "";
    } catch {
      if (count !== refreshCount) return;
      indexNotice = t("无法刷新批次索引，正在使用本页可用的索引快照。",
        "The batch index could not be refreshed. Using the index snapshot available on this page.");
    }
    verified = new Map();
    requests = new Map();
    byID("cr-refresh").disabled = false;
    route();
  }

  function exportComments() {
    const payload = comments.exportAll();
    if (!payload.comments.length) {
      updateNotice(t("暂无可导出的已保存评论。", "There are no saved comments to export."));
      return;
    }
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([JSON.stringify(payload, null, 2) + "\n"], { type: "application/json" }));
    a.download = "cross-review-comments.json";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 5000);
    comments.markExported();
    updateNotice(t("已触发评论下载。", "The comments download has started."));
  }

  byID("cr-batch").onchange = event => {
    const batch = catalogue.batches.find(item => item.id === event.target.value);
    if (batch) {
      filter = "all";
      select(batch);
    }
  };
  byID("cr-list").onclick = event => {
    const id = event.target.closest("[data-question]")?.dataset.question;
    const batch = current?.batch;
    const question = batch?.questions.find(item => item.id === id);
    if (question) openQuestion(batch, question);
  };
  filters.forEach(([id]) => {
    byID("cr-filter-" + id).onclick = () => {
      filter = id;
      renderList();
    };
  });
  root.querySelector(".cr-mobile-nav").onclick = event => {
    const id = event.target.closest("[data-jump]")?.dataset.jump;
    if (!id) return;
    event.preventDefault();
    const target = byID(id);
    if (!target || target.hidden) return;
    target.focus({ preventScroll: true });
    target.scrollIntoView();
  };
  byID("cr-refresh").onclick = refresh;
  byID("cr-export").onclick = exportComments;
  byID("cr-language").onclick = event => {
    if (comments.dirty() && !confirm(t("切换语言将关闭当前页面。未导出的评论和未保存的编辑将丢失。确定继续？",
      "Switching language closes this page. Unexported comments and unsaved edits will be lost. Continue?"))) {
      event.preventDefault();
      return;
    }
    if (comments.dirty() && !event.ctrlKey && !event.metaKey && !event.shiftKey && !event.altKey) {
      window.removeEventListener("beforeunload", leave);
    }
  };
  function leave(event) {
    if (!comments.dirty()) return;
    event.preventDefault();
    event.returnValue = "";
  }
  window.addEventListener("beforeunload", leave);
  window.addEventListener("hashchange", route);
  if (portable) route();
  else refresh();
})();
