(()=>{'use strict';
const $=id=>document.getElementById(id), esc=v=>String(v??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const dataURL='law-review-data/', cache=new Map();const factsByPath=new Map();let index,doc,law,version,route,article,para,quote,review,selected,opened=new Set(),treeVisible=false,request=0,drawer=false,returnControl=null,timelineMessage='',timelineFocus=false,reviewUnavailableMessage='';
const get=async file=>{if(!cache.has(file)){const response=await fetch(dataURL+file);if(!response.ok)throw Error('无法读取来源资料');cache.set(file,await response.json());while(cache.size>12){const oldest=[...cache.keys()].find(k=>k!=='index.json');cache.delete(oldest)}}return cache.get(file)};
const hash=p=>'#'+new URLSearchParams(Object.entries({...route,...p}).filter(([,v])=>v!==undefined&&v!==null&&v!==''));
const go=p=>{location.hash=hash(p)};const link=(p,text,cl='')=>`<a class="${cl}" href="${esc(hash(p))}">${esc(text)}</a>`;
const today=()=>{const d=new Date();return [d.getFullYear(),String(d.getMonth()+1).padStart(2,'0'),String(d.getDate()).padStart(2,'0')].join('-')};
const validDay=d=>/^\d{4}-\d{2}-\d{2}$/.test(d)&&Number.isFinite(Date.parse(d))&&new Date(d).toISOString().slice(0,10)===d;
function effectiveChoice(versions,query){
 const exact=query.length>10, day=query.slice(0,10);
 if(!validDay(day)|| (exact&&(!/(Z|[+-]\d\d:\d\d)$/.test(query)||!Number.isFinite(Date.parse(query)))))return {message:'请输入有效日期；精确时刻须包含时区'};
 if(exact&&versions.some(v=>v.precision==='date'&&v.effective===day))return {message:'该日含日期精度的生效登记，无法判断日内适用版本；请直接选择登记版本'};
 if(!exact&&versions.some(v=>v.precision!=='date'&&v.effective.slice(0,10)===day))return {message:'此日期有精确版本时刻，请输入含时区的具体时刻'};
 const eligible=versions.filter(v=>v.precision==='date'||!exact?v.effective.slice(0,10)<=day:Date.parse(v.effective)<=Date.parse(query));
 if(!eligible.length)return {message:'所选日期早于独立档案覆盖范围'};
 const next=eligible.at(-1),same=eligible.filter(v=>v.effective===next.effective);
 if(same.length>1)return {message:'存在同一登记生效时刻的多个版本，请直接选择登记版本'};
 if(next.precision==='date'&&next.effective===day){
   if(exact)return {message:'该版本仅登记日期，无法判断所给日内时刻；请选择登记版本'};
   return {next,message:'该日期是版本生效登记日；日内时刻未登记'};
 }
 return {next,message:'已定位档案中最近的登记生效版本；未判断其他法源'};
}
function defaultVersion(l){return effectiveChoice(l.versions,today()).next||l.versions.at(-1)}
function parse(){const p=new URLSearchParams(location.hash.slice(1));return {
 law:p.get('law'),edition:p.get('edition'),article:p.get('article'),p:p.get('p'),s:p.get('s'),
 view:p.get('view')==='review'?'review':'read',historical:p.get('historical')||'',
 scope:p.get('scope')==='chapter'?'chapter':'law'
}}
function landmark(p={}){
 return {view:'read',historical:'',p:null,s:null,...p}
}
function switchEdition(next,message=''){
 if(next===version){if(message){timelineMessage=message;timeline()}return}
 timelineFocus=true;
 timelineMessage=(message?message+'。':'')+'已切换至该版原文；同条号仅作导航，不推定跨版条文或句子身份相同。';
 go(landmark({edition:next.edition,article:route.article}));
}
function clearReview(){
 review=null;factsByPath.clear();selected=null;quote=null;returnControl=null;treeVisible=false;opened.clear();drawer=false;
 reviewUnavailableMessage='';$('inspector').classList.remove('drawer');$('inspector').hidden=true;
 if(globalThis.CSS?.highlights)CSS.highlights.delete('selected-source')
}
function unavailable(message){
 clearReview();
 const fallback=law||index.laws.find(l=>l.law===route.law)||index.laws[0],requestedVersion=fallback.versions.find(v=>v.edition===route.edition),registered=version||requestedVersion||defaultVersion(fallback);
 const fallbackArticle=doc?(article?.article||null):(fallback.law===route.law&&requestedVersion?route.article:null);
 const requestText=[route.law,route.edition,route.article,route.p,route.s].filter(x=>x!==null).join(' / ');
 $('main').innerHTML=`<section class="source-unavailable"><h1>无法定位所请求的法源</h1><p class="notice" role="alert">${esc(message)}</p><p class="source-meta">请求位置：${esc(requestText||'未指定')}</p>${para?.unresolvedText!==undefined?`<div class="unresolved-block"><span class="tag">原文块 · 句界未核</span><p>${esc(para.unresolvedText)}</p></div>`:''}<p>${link(landmark({law:fallback.law,edition:registered.edition,article:fallbackArticle,scope:'law'}),doc?'查看本版原文':'返回已登记法律原文')}</p></section>`;
 if(doc)$('main').insertAdjacentHTML('beforeend',sourceDetails());
 if(!doc){$('timeline').innerHTML='<p class="source-meta">未选定有效登记版次。</p>';$('toc').innerHTML='';$('crumb').textContent='未定位法源'}
 $('read-link').href=hash(landmark({law:fallback.law,edition:registered.edition,article:fallbackArticle,scope:'law'}));
 $('review-link').removeAttribute('href');$('review-link').setAttribute('aria-disabled','true');
}
function sourceLabel(s){return typeof s==='string'?s:Array.isArray(s)?s.map(x=>x.edition+' · '+x.sha256.slice(0,12)).join(' / '):'独立档案'}
const key=()=>`${article.article}-${para.address}-${route.s}`;
const pos=()=>`${article.label}${article.article==='0'?' · 第'+para.address+'段':' · 第'+para.address+'款'} · 第${route.s}句`;
function timeline(){const versions=law.versions, i=versions.indexOf(version), lo=Math.max(0,Math.min(i-3,versions.length-7)), visible=versions.slice(lo,lo+7),fine=versions.some(v=>v.precision!=='date');$('timeline').innerHTML=`<div><div class="timeline-wrap"><button id="older" aria-label="上一个版本" ${i===0?'disabled':''}>‹</button><div class="timeline-track" role="group" aria-label="附近登记版本 ${lo+1} 至 ${lo+visible.length}，总共 ${versions.length}">${visible.map((v,j)=>`<button data-edition="${esc(v.edition)}" aria-current="${v===version}" tabindex="${v===version?0:-1}" title="登记版本 ${esc(v.edition)}；生效登记 ${esc(v.effective)}">${esc(v.edition)}</button>`).join('')}</div><button id="newer" aria-label="下一个版本" ${i===versions.length-1?'disabled':''}>›</button></div><div class="time-meta">所选版本：${esc(version.edition)}　·　登记生效：${esc(version.effective)}${version.precision==='date'?'（日期精度；时刻未登记）':''}　·　${i+1}/${versions.length}${version.reviewCoverage?'　·　当前审阅 '+version.reviewCoverage.current+'/'+version.reviewCoverage.sentences+' 可定位句'+(version.reviewCoverage.unresolvedBlocks?' · '+version.reviewCoverage.unresolvedBlocks+' 原文块待核':''):''}</div></div><form class="datejump" id="datejump"><label for="jump-date">按日期查找</label><input type="${fine?'text':'date'}" id="jump-date" aria-label="查询日期或有时区的时刻" ${fine?'placeholder="YYYY-MM-DDTHH:mm+08:00"':''} required><button>定位</button><span class="time-meta" role="status">${esc(timelineMessage)}</span></form>`;
 const choose=j=>{if(j>=0&&j<versions.length) switchEdition(versions[j])};$('older').onclick=()=>choose(i-1);$('newer').onclick=()=>choose(i+1);$('timeline').querySelectorAll('[data-edition]').forEach(b=>b.onclick=()=>choose(versions.findIndex(v=>v.edition===b.dataset.edition)));
 const track=$('timeline').querySelector('.timeline-track');track.onkeydown=e=>{const target={ArrowLeft:i-1,ArrowRight:i+1,Home:0,End:versions.length-1}[e.key];if(target!==undefined){e.preventDefault();choose(target)}};const shouldFocus=timelineFocus;timelineFocus=false;{const b=track.querySelector('[aria-current=true]');if(shouldFocus)b?.focus({preventScroll:true});if(b)track.scrollLeft=Math.max(0,b.offsetLeft-(track.clientWidth-b.clientWidth)/2)}let wheelAt=0;track.addEventListener('wheel',e=>{if(Math.abs(e.deltaX)>Math.abs(e.deltaY)&&Math.abs(e.deltaX)>20&&Date.now()-wheelAt>350){e.preventDefault();wheelAt=Date.now();choose(i+(e.deltaX>0?1:-1))}},{passive:false});let start=null;track.addEventListener('touchstart',e=>start=e.touches[0].clientX,{passive:true});track.addEventListener('touchend',e=>{if(start!==null){let dx=e.changedTouches[0].clientX-start;if(Math.abs(dx)>55)choose(i+(dx<0?1:-1));start=null}},{passive:true});
 $('datejump').onsubmit=e=>{e.preventDefault();const choice=effectiveChoice(versions,$('jump-date').value.trim());timelineMessage=choice.message;if(!choice.next){timeline();return}switchEdition(choice.next,choice.message)};
}
function toc(){let groups=new Map;for(const a of doc.articles){const c=a.chapter||'条文';if(!groups.has(c))groups.set(c,[]);groups.get(c).push(a)}
 $('toc').innerHTML=`<details class="law-picker"><summary>切换法律</summary><input id="law-search" type="search" placeholder="搜索 ${index.laws.length} 部已登记法律" aria-label="搜索法律名称或登记标识"><ul class="lawlist" id="lawlist"></ul><div class="law-pagination"><button id="law-prev" aria-label="上一页法律">‹</button><span id="law-page" class="source-meta" role="status"></span><button id="law-next" aria-label="下一页法律">›</button></div></details><h2 class="article-nav-title">条文导航</h2><input id="search" type="search" placeholder="搜索本法条文或关键词" aria-label="搜索本法条文或关键词"><div id="chapters">${[...groups].map(([c,aa])=>`<details ${aa.includes(article)?'open':''}><summary>${esc(c)}</summary><ul class="articlelist">${aa.map(a=>`<li data-text="${esc((a.label+' '+a.paragraphs.flatMap(p=>p.sentences.concat(p.unresolvedText||'')).join('')).slice(0,10000))}">${link(landmark({article:a.article}),a.label,a===article?'current':'')}</li>`).join('')}</ul></details>`).join('')}</div>`;
 let page=0;const pageSize=10;const drawLaws=()=>{const q=$('law-search').value.trim().toLowerCase();let list=index.laws.filter(l=>!q||(l.title+' '+l.law).toLowerCase().includes(q));if(!q)list=[law,...list.filter(l=>l!==law)];const count=Math.max(1,Math.ceil(list.length/pageSize));page=Math.min(page,count-1);$('lawlist').innerHTML=list.slice(page*pageSize,(page+1)*pageSize).map(l=>`<li>${link(landmark({law:l.law,edition:defaultVersion(l).edition,article:null,scope:'law'}),l.title,l===law?'current':'')}</li>`).join('');$('law-page').textContent=`${list.length} 部 · ${page+1}/${count}`;$('law-prev').disabled=page===0;$('law-next').disabled=page>=count-1;};
 $('law-search').oninput=()=>{page=0;drawLaws()};$('law-prev').onclick=()=>{if(page>0){page--;drawLaws()}};$('law-next').onclick=()=>{page++;drawLaws()};drawLaws();
 $('search').oninput=e=>{const q=e.target.value.trim();$('chapters').querySelectorAll('details').forEach(d=>{let any=false;d.querySelectorAll('li').forEach(li=>{li.hidden=!!q&&!li.dataset.text.includes(q);any||=!li.hidden});d.hidden=!any;if(q&&any)d.open=true})};}
function fields(pairs){return `<dl class="fields">${pairs.map(([l,v])=>`<dt>${esc(l)}</dt><dd>${esc(v??'未导出')}</dd>`).join('')}</dl>`}
function sourceInfo(){return `<section><h2>版本与来源</h2>${fields([['登记版本',doc.edition],['生效日期',doc.effective],['档案',sourceLabel(doc.source)],['源校验值',doc.sha256],['当前审阅覆盖',doc.reviewCoverage?doc.reviewCoverage.current+'/'+doc.reviewCoverage.sentences+' 可定位句'+(doc.reviewCoverage.unresolvedBlocks?'；'+doc.reviewCoverage.unresolvedBlocks+' 原文块句界待核':'')+(doc.reviewCoverage.emptyArticles?'；'+doc.reviewCoverage.emptyArticles+' 条档案无正文':''):'未导出']])}<p class="source-meta">源码版本 ${esc(index.revision)}${index.sourceDirty?'（未提交源变更，仅原文）':''}</p></section>`}
function sourceDetails(){return '<details class="review-details source-details"><summary>版本、档案与校验信息</summary>'+sourceInfo()+'</details>'}
function reading(){
 const chapter=doc.articles.filter(a=>a.chapter===article.chapter);
 const group=route.scope==='chapter'?chapter:doc.articles;
 const groups=new Map;for(const a of group){const heading=a.chapter||'条文';if(!groups.has(heading))groups.set(heading,[]);groups.get(heading).push(a)}
 const actual=a=>a.paragraphs.some(p=>p.sentences.length);
 const articleHTML=a=>`<section class="article" id="article-${esc(a.article)}"><h3>${actual(a)?link({article:a.article,p:a.paragraphs.find(p=>p.sentences.length).address,s:'1',view:'review',historical:''},a.printedLabel||a.label):link(landmark({article:a.article}),a.printedLabel||a.label)}</h3>${a.paragraphs.length?a.paragraphs.map(p=>p.unresolvedText!==undefined?`<div class="unresolved-block"><span class="tag">原文块 · 句界未核</span><p>${esc(p.unresolvedText)}</p></div>`:`<p class="paragraph"><a class="para" href="${esc(hash({article:a.article,p:p.address,s:'1',view:'review',historical:''}))}" title="审阅本${a.article==='0'?'段':'款'}首句">${esc(p.address)}</a>${p.sentences.map((s,i)=>link({article:a.article,p:p.address,s:String(i+1),view:'review',historical:''},s,'sentence-link')).join('')}</p>`).join(''):'<p class="empty">独立档案保留条号，但未记录正文。</p>'}</section>`;
 $('main').innerHTML=`<h1 class="doc-title">${esc(doc.title)}</h1><p class="source-meta" style="text-align:center">登记版本 ${esc(doc.edition)}　·　独立原文</p><nav class="read-scope" aria-label="原文阅读范围">${link(landmark({scope:'law'}),'全文',route.scope==='law'?'active':'')}${link(landmark({scope:'chapter'}),'本章',route.scope==='chapter'?'active':'')}</nav>${[...groups].map(([heading,aa])=>`<section class="chapter"><h2 class="chapter-title">${esc(heading)}</h2>${aa.map(articleHTML).join('')}</section>`).join('')}`;
 $('main').insertAdjacentHTML('beforeend',sourceDetails());
 if(article!==group[0])requestAnimationFrame(()=>$('article-'+article.article)?.scrollIntoView({block:'start'}));
}
function nodes(n,path=[],list=[]){list.push({n,path});(n.children||[]).forEach((c,i)=>nodes(c,path.concat(i),list));return list}const nk=p=>p.join('.');const text=n=>n.text??(n.children||[]).map(text).join('');const fFor=p=>factsByPath.get(nk(p))||[];
function category(n,p){const raw=n.category||n.cat||n.pos||n.upos;let known=typeof raw==='string'?raw:raw?.value;const fs=fFor(p),dep=fs.find(f=>f.kind==='dependency'),cats=fs.filter(f=>['syntacticCategory','category','partOfSpeech','phraseCategory','upos','cat'].includes(f.kind)).map(f=>f.text.replace(/^句法类别：|。$/g,''));return [...(cats.length?cats:[known||(!n.children?'词项':p.length===0?'句子':'结构')]),dep?.text?.replace(/^句法标记：|。$/g,'')].filter(Boolean).join(' · ')}
const preview=(v,limit=54)=>Array.from(v).length>limit?Array.from(v).slice(0,limit).join('')+'…':v;
function tree(n,p=[]){const k=nk(p),children=n.children||[],isOpen=opened.has(k);return `<li><div class="tree-row ${selected&&nk(selected)===k?'selected':''}">${children.length?`<button class="tree-disclose" aria-expanded="${isOpen}" data-expand="${esc(k)}" aria-label="${isOpen?'折叠':'展开'}子树">${isOpen?'▾':'▸'}</button>`:'<span class="tree-disclose"></span>'}<button class="tree-node ${children.length?'':'leaf'}" data-node="${esc(k)}" title="${esc(text(n))}" aria-label="${esc(text(n))}">${esc(p.length?preview(text(n)):'整句')}<span class="tag">${esc(category(n,p))}</span></button></div>${isOpen&&children.length?`<ul>${children.map((c,i)=>tree(c,p.concat(i))).join('')}</ul>`:''}</li>`}
function logicalDiff(c){const block=c.logicalDifference;if(!block)return '';const labels={established:'假设成立',negated:'假设不成立',undetermined:'假设未知'};const byId=new Map(nodes(review.tree).map(x=>[x.n.nodeId,x.n]));return '<section class="model-group"><h3>条件式逻辑差异</h3><p class="source-meta">以下纯符号假设来自相同的真实条件节点，证明两个解释的逻辑结果可以不同；不是个案事实、行政行为、适用时间或现实法律结论。</p>'+block.pairs.map(p=>'<article class="model"><h4>'+esc(p.leftLabel)+' ↔ '+esc(p.rightLabel)+'</h4><p>'+esc(labels[p.leftStatus])+' / '+esc(labels[p.rightStatus])+'（计算结果）</p><details><summary>共同假设及原文节点</summary>'+p.hypotheses.map(h=>'<p>'+esc(text(byId.get(h.nodeId)))+'：'+esc(labels[h.status])+'</p>').join('')+'</details></article>').join('')+'</section>'}
function conditionalDiff(c){const x=c.conditionalDifference;if(!x)return '';const byId=new Map(nodes(review.tree).map(n=>[n.n.nodeId,n.n]));const p=x.pairs[0],m=x.measure;const unit=text(byId.get(m.unitNodeId)),amount=text(byId.get(m.numberNodeId));return '<section class="model-group"><h3>任意共同事实下的条件定理</h3><p class="source-meta">本页未验证实际文书依据、日历、起算日期或具体案件。这里只证明下列条件满足时，两种起算方案的判断会不同；不证明这些条件在现实中存在。</p><article class="model"><h4>'+esc(p.leftLabel)+' ↔ '+esc(p.rightLabel)+'</h4><p>实际法条期间：'+esc(amount+unit)+'</p><p>共同条件：先知关系已确认、两个起算点各有独立验证、日期有效、共同期间规则与假日日历可计算，并且行为发生在较早调整后届满日之后、较晚原始届满日之前。</p><p class="source-meta">已证明的结论：这两个假设下的期限判断相反。不存在、缺失或未知的案件事实不能据此推出超期。</p></article></section>'}
function typedCompetition(n){
 const c=n?.typedCompetition;if(!c)return '';
 const labels={certified:'内核成对差异证书已取得', 'different-certified-edition':'其他版次取得证书，本版未证明','unresolved-certificate':'本版尚未取得完整差异证书','unexported-proof-kind':'当前证明类型尚未导出','logical-certified':'逻辑差异已证 · 现实适用未证','unresolved-logical-difference':'尚未取得完整逻辑差异证明','conditional-theorem':'条件定理已证 · 现实适用未证'};
 const pl={classification:'一般归类',refinement:'附加限定归类',designation:'指定对象归类',conditionGrouping:'条件组合',eventDeadline:'事件期限'};
 const programLabel=p=>typeof p==='object'&&p?pl[Object.keys(p)[0]]||Object.keys(p)[0]:'类型化模型';
 const alternatives=c.alternativesDisplay||[],readingName=(key)=>{const i=alternatives.findIndex(a=>a.keyLabel===key);if(i<0)return key;const label=programLabel(alternatives[i].program);return alternatives.filter(a=>programLabel(a.program)===label).length===1?label:'解释 '+(i+1)+' · '+label};
 return `<section class="model-group"><h3>竞争解释</h3><p class="source-meta">${esc(labels[c.status]||c.status)}；证书仅证明存在不同已知答案，不是法律优先次序、权威意见或具体案件结果。</p>${c.alternativesDisplay?.length?`<div class="model-grid">${c.alternativesDisplay.map(a=>`<article class="model"><h4>${esc(readingName(a.keyLabel))}</h4><details><summary>模型标识与类型化程序</summary><p class="source-meta">${esc(a.keyLabel)}</p><pre>${esc(JSON.stringify(a.program,null,2))}</pre></details></article>`).join('')}</div>`:''}${logicalDiff(c)}${conditionalDiff(c)}${c.pairs?.length?`<h4>已证明的差异配对</h4>${c.pairs.map(p=>`<div class="edge">${esc(readingName(p.leftLabel))} ↔ ${esc(readingName(p.rightLabel))} <span class="tag">内核证书</span></div>`).join('')}`:''}${c.context?`<details><summary>核验的实际上下文</summary><p>${esc(c.context.quotation)}</p><pre>${esc(JSON.stringify(c.context,null,2))}</pre></details>`:''}<details><summary>来源、时间窗口和完整候选字段</summary><pre>${esc(JSON.stringify(c.declaration,null,2))}</pre></details></section>`;
}
function modelBlock(n){const compiled=typedCompetition(n);if(compiled)return compiled;const e=n.interpretationEvidence,ed=n.interpretationEditionEvidence;if(!e&&!ed)return '';const groups=[['parallel','并行解释'],['competing','竞争解释']];return groups.map(([k,label])=>{const rows=e?.[k]||[];return rows.length?`<section class="model-group"><h3>${label}</h3><div class="model-grid">${rows.map(m=>`<article class="model"><div class="model-kind">${esc(m.role||label)}</div><h4>${esc(m.title||m.id)}</h4><details><summary>模型字段与来源</summary><pre>${esc(JSON.stringify(m,null,2))}</pre></details></article>`).join('')}</div></section>`:''}).join('')+(e?.pairs?.length?`<section class="model-group"><h3>竞争证明</h3>${e.pairs.map(p=>`<details class="edge"><summary>${esc(p.left)} ↔ ${esc(p.right)}</summary><pre>${esc(JSON.stringify(p,null,2))}</pre></details>`).join('')}</section>`:'')+(ed?`<details><summary>版本证据</summary><pre>${esc(JSON.stringify(ed,null,2))}</pre></details>`:'')}
function normCandidatePanel(q){const label={duty:'义务',prohibition:'禁止',permission:'允许',power:'权力',right:'权利',exemption:'豁免',definition:'定义',penalty:'罚则',effect:'效力',procedure:'程序',purpose:'目的',other:'其他'};const k=n=>typeof n.kind==='string'?n.kind:Object.keys(n.kind||{})[0];return `<section class="model-group"><p class="source-meta">保持实际抽取记录与内核类型化结构两路；同版同款完整引句一致，只是来源候选配对，不证明语义等价或案件适用。</p>${q.records.map(n=>`<article class="model"><div class="model-kind">${esc(label[k(n)]||k(n))}</div>${fields([['主体',n.who],['行为／规范内容',n.what],['前提',n.conditions?.join('；')],['例外',n.exceptions?.join('；')],['时间',n.when],['数量',n.amount],['范围',n.scope]].filter(([,v])=>v!=null&&v!==''))}<details><summary>完整引文、引用与实际来源摘要</summary><p>${esc(n.quote)}</p><pre>${esc(JSON.stringify({refs:n.refs,nationalSourceDigest:q.nationalSourceDigest,source:q.source},null,2))}</pre></details></article>`).join('')}</section>`;}

// The exact node path is the index key, never spelling or an equal span.
function indexFacts(){factsByPath.clear();for(const fact of review.facts){const k=nk(fact.path);if(!factsByPath.has(k))factsByPath.set(k,[]);factsByPath.get(k).push(fact)}}
function fillReviewIndex(){const list=$('term-list');if(!list||list.childElementCount)return;
 list.innerHTML=nodes(review.tree).filter(({path})=>fFor(path).length).map(({n,path})=>{const k=nk(path),label=category(n,path),full=text(n);return `<button class="model-link ${selected&&nk(selected)===k?'selected':''}" data-term="${esc(k)}" title="${esc(full)}" aria-label="${esc(full+' · '+label+' · 源节点 '+(k||'根'))}"><span>${esc(path.length?preview(full):'整句')} <span class="tag">${esc(label)}</span></span><span class="count">${fFor(path).length} 项</span></button>`}).join('');
 list.querySelectorAll('[data-term]').forEach(b=>b.onclick=()=>activateNode(parsePath(b.dataset.term),b));const search=$('review-node-search');if(search)search.oninput=()=>{const q=search.value.trim().toLowerCase();list.querySelectorAll('[data-term]').forEach(b=>b.hidden=!!q&&!b.getAttribute('aria-label').toLowerCase().includes(q))};}
const nodeAt=p=>p.reduce((n,i)=>n?.children?.[i],review?.tree);const parsePath=s=>s===''?[]:s.split('.').map(Number);
function restoreControl(){const b=returnControl;returnControl=null;if(b?.isConnected&&!b.hidden)b.focus();else if(b?.dataset.node!==undefined){[...$('main').querySelectorAll('[data-node]')].find(x=>x.dataset.node===b.dataset.node)?.focus()}else if(b?.dataset.term!==undefined){$('term-details').open=true;fillReviewIndex();const target=[...$('term-list').querySelectorAll('[data-term]')].find(x=>x.dataset.term===b.dataset.term);if(target?.hidden){const search=$('review-node-search');search.value='';search.oninput()}target?.focus()}else $('main').focus()}
function closeInspector(){drawer=false;$('inspector').hidden=true;$('inspector').classList.remove('drawer');restoreControl()}
function inspector(){const el=$('inspector');if(!review||!drawer){el.hidden=true;return}const n=nodeAt(selected||[]),p=selected||[],fs=fFor(p);el.hidden=false;el.classList.add('drawer');const models=modelBlock(n);
 el.innerHTML=`<div class="inspector-head"><h2>节点审阅</h2><button id="drawer-close" aria-label="关闭节点审阅">×</button></div><p class="node-quote">${esc(text(n))}</p><p class="source-meta">${esc(category(n,p))} · ${esc(review.source.edition)}</p>${models?`<section>${models}</section>`:''}${fs.length?`<section><h3>本节点的解释与关系</h3>${fs.map(f=>`<div class="fact">${esc(f.text)}${f.sourceFacts?.length?`<details><summary>实际来源字段</summary><pre>${esc(JSON.stringify(f.sourceFacts,null,2))}</pre></details>`:''}</div>`).join('')}</section>`:'<p class="source-meta">此节点未导出独立解释或关系事实。</p>'}<details class="review-details"><summary>节点坐标与来源凭据</summary>${fields([['节点',n.nodeId],['源坐标',p.length?p.join('.'):'根节点'],['源身份',review.source.identity],['出自',review.revision],['编译证据',review.packet?'已批准静态包':review.nativeRegistry?'同一源码的实际登记 registry':'独立诊断快照']])}${sourceInfo()}</details>`;
 $('drawer-close').onclick=closeInspector;$('drawer-close').focus();}
function openPath(p){selected=p;for(let i=0;i<p.length;i++)opened.add(nk(p.slice(0,i)));opened.add(nk(p));}
function activateNode(p,control){returnControl=control;openPath(p);drawer=true;renderTree();drawTerms();inspector()}
function renderTree(){const panel=$('tree-panel');if(!panel)return;panel.innerHTML=treeVisible?`<div class="tree"><ul>${tree(review.tree)}</ul></div>`:'';const toggle=$('tree-toggle');toggle.textContent=treeVisible?'收起':'展开第一层';toggle.setAttribute('aria-expanded',treeVisible);
 panel.querySelectorAll('[data-node]').forEach(b=>b.onclick=()=>activateNode(parsePath(b.dataset.node),b));panel.querySelectorAll('[data-expand]').forEach(b=>b.onclick=()=>{let k=b.dataset.expand;if(opened.has(k))opened.delete(k);else opened.add(k);renderTree();[...panel.querySelectorAll('[data-expand]')].find(x=>x.dataset.expand===k)?.focus()});}
function renderContent(){const panel=$('pane');if(!review){panel.innerHTML='<p class="source-meta">此版本仅有独立原文，尚无可显示的句法与模型。</p>';return}
 const found=nodes(review.tree).filter(x=>x.n.typedCompetition||x.n.interpretationEditionEvidence||['parallel','competing','pairs'].some(k=>x.n.interpretationEvidence?.[k]?.length));const norm=review.normSourceCandidates;const certified=found.reduce((total,x)=>total+(x.n.typedCompetition?.pairs?.length||x.n.typedCompetition?.logicalDifference?.pairs?.length||x.n.typedCompetition?.conditionalDifference?.pairs?.length||0),0);
 panel.innerHTML=`<section class="syntax-section"><div class="tree-head"><h2>句法结构</h2><button id="tree-toggle" aria-controls="tree-panel"></button></div><div id="tree-panel"></div></section>${found.length?`<details class="review-details" id="competition-details"><summary>竞争与解释模型 <span class="count">${found.length} 个来源节点${certified?' · '+certified+' 项差异已证':''}</span></summary>${found.map(x=>`<button class="model-link" data-node="${esc(nk(x.path))}">${esc(preview(text(x.n)))} <span aria-hidden="true">›</span></button>`).join('')}</details>`:''}${norm?.records?.length?`<details class="review-details" id="norm-details"><summary>独立 Norm 原文候选 <span class="count">${norm.records.length} 条 · 非语义等价证明</span></summary>${normCandidatePanel(norm)}</details>`:norm?`<p class="source-meta">独立 Norm：${esc(({'no-exact-quote':'无完整引文配对','unavailable-source':'来源未取得','ambiguous-source':'来源有歧义，未配对','parent-only-unpaired':'仅有上位原文，未逐句配对'})[norm.status]||norm.status)}。</p>`:''}`;
 $('tree-toggle').onclick=()=>{treeVisible=!treeVisible;if(treeVisible)opened.add('');else opened.clear();renderTree()};renderTree();panel.querySelectorAll('details [data-node]').forEach(b=>b.onclick=()=>activateNode(parsePath(b.dataset.node),b));}
document.addEventListener('keydown',e=>{if(e.key==='Escape'&&drawer){e.preventDefault();closeInspector()}});
function drawTerms(){if(!review)return;let q=$('source-quote');const chars=Array.from(quote),offsets=[0];chars.forEach(c=>offsets.push(offsets.at(-1)+c.length));let terms=nodes(review.tree).filter(({n,path})=>fFor(path).some(f=>['termReuse','definitionOrigin','declaredBinding'].includes(f.kind))&&Number.isInteger(n.first)&&Number.isInteger(n.stop));const intervals=[];for(const {n,path} of terms){if(n.stop<=n.first||n.stop>chars.length)continue;let lane=0;while(intervals.some(r=>r.lane===lane&&r.first<n.stop&&n.first<r.stop))lane++;intervals.push({first:n.first,stop:n.stop,lane,path,n})}const overlay=$('term-underlay');if(!overlay)return;overlay.innerHTML='';const base=q.getBoundingClientRect();const tn=$('quote-text').firstChild;if(!tn)return;if(globalThis.CSS?.highlights&&globalThis.Highlight){CSS.highlights.delete('selected-source');const n=selected?nodeAt(selected):null;if(n&&Number.isInteger(n.first)&&Number.isInteger(n.stop)&&n.stop<=chars.length){const r=document.createRange();r.setStart(tn,offsets[n.first]);r.setEnd(tn,offsets[n.stop]);CSS.highlights.set('selected-source',new Highlight(r))}}for(const it of intervals){let range=document.createRange();range.setStart(tn,offsets[it.first]);range.setEnd(tn,offsets[it.stop]);for(const r of range.getClientRects()){const b=document.createElement('button');b.style.cssText=`left:${r.left-base.left}px;top:${r.bottom-base.top+it.lane*4}px;width:${r.width}px`;b.setAttribute('aria-label','审阅术语或模型节点 '+text(it.n));b.title=text(it.n);if(selected&&nk(selected)===nk(it.path))b.classList.add('selected');b.tabIndex=-1;b.dataset.term=nk(it.path);b.onclick=()=>activateNode(it.path,b);overlay.append(b)}} $('term-list').querySelectorAll('[data-term]').forEach(b=>b.classList.toggle('selected',!!selected&&nk(selected)===b.dataset.term));}
function ready(){if(review)indexFacts();if(!para.sentences.length){$('main').innerHTML=`<h1>${esc(article.printedLabel||article.label)}</h1><p class="empty">独立档案尚无已核实的本处句界或正文，不能生成句级模型或假定句编号。</p>${para.unresolvedText!==undefined?`<p class="source-quote">${esc(para.unresolvedText)}</p>`:''}<p>${link({view:'read',historical:''},'返回本条原文')}</p>`;$('main').insertAdjacentHTML('beforeend',sourceDetails());return}const all=doc.articles.flatMap(a=>a.paragraphs.flatMap(p=>p.sentences.map((_,i)=>({article:a.article,p:p.address,s:String(i+1)}))));const cur=all.findIndex(x=>x.article===article.article&&x.p===para.address&&x.s===route.s);let entry=article.reviews?.[key()];$('main').innerHTML=`<h1>${esc(pos())}</h1><div class="navrow">${cur>0?link({...all[cur-1],historical:''},'‹ 上一句'):'<span>已是首句</span>'}<span>${cur+1} / ${all.length} 句</span>${cur+1<all.length?link({...all[cur+1],historical:''},'下一句 ›'):'<span>已是末句</span>'}</div><div id="source-quote" class="source-quote"><span id="quote-text">${esc(quote)}</span><span id="term-underlay" class="underlay"></span></div><details id="term-details" class="review-details term-details" ${factsByPath.size?'':'hidden'}><summary>术语及审阅节点 <span class="count">${factsByPath.size} 个节点</span></summary><p class="source-meta">选择实际源节点，查看本节点的全部已导出解释、关系与证据。</p>${factsByPath.size>30?'<input type="search" id="review-node-search" aria-label="搜索本句审阅节点" placeholder="搜索本句节点或句法类别">':''}<div id="term-list" class="review-node-list"></div></details><div class="source-meta">${esc(doc.edition)} · 独立原文已定位　${link(landmark(),'返回本文')}</div>${reviewUnavailableMessage?`<p class="notice" role="status">${esc(reviewUnavailableMessage)}</p>`:''}${review&&!review.current?`<div class="notice">独立审阅快照（非当前已批准全量审阅证据）。${link({historical:''},'返回当前版本证据')}</div>`:!review&&entry?.historical?`<div class="notice">当前语义资料尚未导出。${link({historical:'1'},'查看独立历史审阅快照')}</div>`:''}<div class="pane" id="pane"></div>`;if(review){treeVisible=true;opened.add('')}renderContent();$('term-details').addEventListener('toggle',()=>{if($('term-details').open&&review)fillReviewIndex()});$('main').insertAdjacentHTML('beforeend',sourceDetails());inspector();requestAnimationFrame(drawTerms);}
async function render(){
 const token=++request;route=parse();law=null;version=null;doc=null;article=null;para=null;clearReview();
 $('review-link').removeAttribute('href');$('review-link').setAttribute('aria-disabled','true');
 $('main').innerHTML='<p class="source-meta">正在读取所请求的法源…</p>';$('inspector').innerHTML='';$('timeline').innerHTML='<p class="source-meta">正在读取登记版次…</p>';
 const params=new URLSearchParams(location.hash.slice(1));
 if(['law','edition','article','p','s','view','historical','scope'].some(k=>params.getAll(k).length>1)){
   unavailable('链接包含重复的法源坐标，无法唯一确定来源。');return
 }
 if(route.view==='review'&&[route.law,route.edition,route.article,route.p,route.s].some(v=>v===null||v==='')){
   unavailable('逐句审阅链接必须明确法律、登记版次、条号、款和句序。');return
 }
 law=route.law===null?index.laws[0]:index.laws.find(l=>l.law===route.law);
 if(!law){unavailable('所请求的法律标识未登记。');return}
 route.law=law.law;
 version=route.edition===null?defaultVersion(law):law.versions.find(v=>v.edition===route.edition);
 if(!version){unavailable('所请求的登记版次不在独立档案中。');return}
 route.edition=version.edition;
 try{
  const d=await get(version.file);if(token!==request)return;
  if(d.law!==law.law||d.edition!==version.edition||!Array.isArray(d.articles)){unavailable('登记版次与实际原文数据不符。');return}
  doc=d;article=route.article===null?doc.articles[0]:doc.articles.find(a=>a.article===route.article);
  if(!article){timeline();toc();unavailable('所请求的条号不在该登记版次原文中。');return}
  route.article=article.article;
  $('crumb').innerHTML=`${link(landmark({article:null,scope:'law'}),doc.title)}　›　${esc(article.chapter)}　›　${esc(article.label)}`;
  $('read-link').href=hash(landmark({scope:'law'}));
  const first=article.paragraphs.find(p=>p.sentences.length);
  if(first){$('review-link').removeAttribute('aria-disabled');$('review-link').href=hash({view:'review',historical:'',p:route.view==='review'?route.p:first.address,s:route.view==='review'?route.s:'1'})}
  $('read-link').classList.toggle('active',route.view==='read');$('review-link').classList.toggle('active',route.view==='review');
  timeline();toc();
  if(route.view==='review'){
   para=article.paragraphs.find(p=>p.address===route.p);
   if(!para){unavailable('所请求的款/段不在该登记版次条文中。');return}
   if(!para.sentences.length){unavailable('该原文块的句界尚未核实，不能定位句级来源。');return}
   if(!/^[1-9][0-9]*$/.test(route.s)||!Number.isSafeInteger(Number(route.s))||Number(route.s)>para.sentences.length){
     unavailable('所请求的句子编号在该登记版次对应款/段中不存在。');return
   }
   quote=para.sentences[Number(route.s)-1];
   const entries=article.reviews?.[key()],historical=route.historical==='1';
   const file=historical?entries?.historical:entries?.current;
   if(file){
     try{
      const r=await get(file);if(token!==request)return;
      const s=r.source,p=s?.position,path=p?.path;
      if(s?.registration==='registered'&&s.quotation===quote&&s.edition===doc.edition&&s.law===doc.law&&String(s.articleKey)===article.article&&String(p?.articleKey)===article.article&&Array.isArray(path)&&[1,2].includes(path.length)&&String(path[0])===route.p&&String(path[1]??1)===route.s&&p.sha256===doc.sha256&&r.current===!historical&&(historical||r.revision===index.revision))review=r;
      else reviewUnavailableMessage='审阅数据的登记来源与请求位置不一致，已拒绝展示模型。';
     }catch(e){if(token!==request)return;reviewUnavailableMessage='未能读取该句的审阅数据，保留已核实原文。'}
   }
   ready()
  }else{
   route.p=null;route.s=null;reading()
  }
  $('toc').classList.remove('open');$('toc-toggle').setAttribute('aria-expanded','false');
 }catch(e){if(token===request)unavailable(e.message)}
}
$('toc-toggle').onclick=()=>{const state=$('toc').classList.toggle('open');$('toc-toggle').setAttribute('aria-expanded',state)};window.addEventListener('resize',()=>{if(route?.view==='review')drawTerms()});window.addEventListener('hashchange',render);get('index.json').then(x=>{index=x;for(const l of index.laws)l.versions.sort((a,b)=>a.effective.slice(0,10).localeCompare(b.effective.slice(0,10))||((a.precision!=='date'&&b.precision!=='date')?Date.parse(a.effective)-Date.parse(b.effective):a.effective.localeCompare(b.effective)));render()}).catch(e=>$('main').textContent=e.message);
})();
