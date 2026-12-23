"""Frozen research front end. No domain/id lookup, no access to court disposition.
The bounded unit is a reported claim excerpt; positions index Unicode code points.
"""
from pathlib import Path
import json,re,sys,runpy
# Inventory of requested objects. Vocabulary intentionally not inferred from model functions.
TERMS={
 'pay':r'支付|给付|付清|付给|偿付|补发|补足|发放|退赔|结清|给薪|退费|退款|退钱|偿还|追偿|赔付|赔偿|赔款|罚息|赔钱|补偿|赔付|清偿|索赔|索要|还款',
 'fund':r'[\d一二三四五六七八九十百千万零两点,.]+\s*元|价款|款项|货款|房款|贷款|借款|尾款|定金|订金|利息|本金|工程款|租金|押金|价金|保证金|抚慰金|救济金|违约金|经济损失|医疗费|损失费|损害赔偿|抚养费|加班费|劳务费|工资|劳动报酬|年终奖|奖金|待遇差额|保险金|服务费|补助金|赔偿金|赔偿款|礼金|彩礼|补偿款',
 'return':r'退还|返还|归还|退回|返给',
 'scope':r'确认|认定|判令|判决|请求|要求|主张|诉请|诉求|诉称|裁决|责令|赔礼道歉|停止|消除|删除|排除|撤[销消]|宣告|恢复|履行|纠正|注销|变更|无效|解除|终止|公开|停止侵害|准予|驳回|撤回|道歉|办理|重作|提供|交付|继续|不予受理|撤诉|离婚|更正|移除|拆除',
 'drop':r'不(?:再|另行?|予|作|曾|应)?(?:提出|要求|请求|主张|索要|诉请|申请)|未(?:曾|另行?)?(?:提出|要求|请求|主张|申请)|没有(?:提出|要求|请求|主张|申请)|撤回|撤销该项请求|撤诉|放弃|不予追究|无意主张',
 'exempt':r'无需|无须|不需要|不必|不应当?|不须|免于|免除|免付|无义务|无[须需]承担|不承担|不用|不负|不支付|不向|不予支付|不予赔偿|不再支付|毋须',
 'renew':r'另行请求|同时要求|但(?:仍|另|又)?(?:请求|要求|主张)|又(?:请求|要求|主张)|诉请|请求|要求|判令|主张',
 'unclear':r'未披露|未明确|未列明|未载|不详|请求不明|诉求不明|未交代|未说明|不清楚|无法判断|是否主张',
 'context':r'约定|价值|曾经|交易额|原价|已(?:经)?支付|已(?:经)?给付|合同金额|标价|罚款|标的额',
 'cost':r'诉讼费|案件受理费|保全申请费|诉讼费用|本案受理费',
 'other':r'合同|协议|关系|工伤|决定|行为|处罚|撤销|无效|权利|名誉|名权|劳动关系|责任|侵权|证明|权属|判决|人事关系|所有权|免职|违法|登记|恢复|证书|信息|记录|解除|备案|条款|仲裁裁决',
}
R={k:re.compile(v) for k,v in TERMS.items()}
def has(k,s):return bool(R[k].search(s))
def parse(text):
    if not isinstance(text,str) or not text.strip():raise ValueError('empty excerpt')
    acts=[]; targets=[]; doubt=False; off=False; neg=False; monetary=False
    for part in re.finditer(r'[^。，,；;\n！？!?]+',text):
        s=part.group();offset=part.start(); prev=text[offset-1:offset]
        if prev not in ['，',',']:off=neg=monetary=False
        if has('unclear',s):doubt=True
        # A new request head resets outer/inner context, a coordinated object inherits it.
        s0=re.sub(r'并非不(?:再)?(?:请求|主张|要求)','明确请求',s)
        drop=has('drop',s0)
        if has('renew',s0) and not drop: off=neg=monetary=False
        if drop: off=True
        if has('exempt',s0) and not re.search('并非无需|并非无须|不是无需|不得不支付',s0):neg=True
        if re.search('并非无需|并非无须|不是无需|不得不支付',s0):neg=False
        # A bare figure may be a price in the factual background. Exclude court fees.
        t=R['cost'].sub('',s)
        payable=has('pay',t)
        cash=has('fund',t)
        returned=has('return',t)
        context=has('context',t)
        ignore=has('cost',s) and not cash and not re.search('损失|赔偿|补偿',t)
        issue=bool(re.search('驳回|不予支持|免除|无需|不必|无须|不支付',t))
        if has('scope',s) or returned or drop or payable: acts.append(s)
        if (has('scope',s) or returned) and not ignore:
            targets.append(dict(at=offset,span=s,kind='act',off=off,exempt=neg))
        # Money is a candidate question independent of whether the claimant wants to pay.
        wanted=payable or (cash and (returned or monetary or issue or has('scope',t) or
                bool(re.search('承担|赔付|补缴|退|判给|索|计|给|拖欠|补齐|折价',t))))
        if context and not (returned or re.search('(?:责令|判令|要求|请求|主张).{0,14}(?:支付|给付|赔偿|退还|补偿|退赔|补发)',t)):wanted=False
        if re.search('赔偿协议|补偿决定|赔偿决定|赔偿协议书|补偿协议|补偿安置方案|补偿标准',t) and not (cash or re.search('支付|给付|赔偿损失',t)):wanted=False
        if ignore:wanted=False
        if wanted:
            monetary=True
            targets.append(dict(at=offset,span=s,kind='money',off=off,exempt=neg))
    return dict(targets=targets,stage=bool(acts),unclear=doubt)
def decide(tree,ignore=False):
    cand=[x for x in tree['targets'] if x['kind']=='money' and (ignore or not x['off'])]
    if not cand:
        return ('no','none') if tree['stage'] and not tree['unclear'] else ('unknown','unknown')
    dirs={x['exempt'] and not ignore for x in cand}
    return 'yes', ('both' if len(dirs)==2 else 'exempt' if True in dirs else 'pay')
def main(facts,legacy):
    if not facts or len({x['id'] for x in facts})!=len(facts):raise ValueError('missing or duplicate')
    out=[]
    for row in facts:
        assert set(row)=={'id','text'} and type(row['id']) is str
        text=row['text']
        tree=parse(text);ask,dr=decide(tree)
        old=[legacy(x,text)[0] for x in ('F','L','W')]
        out.append(dict(id=row['id'],ask=ask,direction=dr,handled=ask,
            no_scope=decide(tree,True)[0],flat_direction=decide(tree,True)[1],
            legacy='yes' if 'yes' in old else 'no' if 'no' in old else 'unknown',**tree))
    return out
if __name__=='__main__':
    root=Path(__file__).parent
    data=json.loads(Path(sys.argv[1]).read_text('utf-8-sig'))
    first=main(data,runpy.run_path(str(root/'legacy.py'))['screen'])
    print(json.dumps(first,ensure_ascii=False,indent=2))
