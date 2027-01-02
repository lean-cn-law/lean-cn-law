"""Prospective request-side screen only. No decisions, source identifiers or facts."""
import json,re,sys
from pathlib import Path
terms={
'payment':r'支付|给付|赔偿[款金]|补偿|金额|[0-9一二三四五六七八九十百千万零]+(?:\.\d+)?\s*[元万]|[一二三四五六七八九十百\d]+倍|损失|罚金|给钱|赔付|获赔',
'restitution':r'返还|归还|退[一二三四五六七八九十\d货回还款赔价]|退款|退钱|退费|退差',
'liability':r'违约|侵权|追偿|连带|赔礼|道歉|补缴|补发|费用|工资|待遇|开支|惩罚.*数额',
'performance':r'履行|停止|解除|终止|销毁|消除影响|交付|恢复|补办|离职证明|合同撤销',
'remedy':r'撤销|重作|重[新做]作|责令|确认.*违法|改判.*[金款元]|撤[消回]决定',
}
base={'F':r'确定.*(?:承担|应否)|是否.*(?:赔偿|适用)|确认.*(?:赔偿|责任)',
'L':r'确认.*(?:不生效|无效力|超出.*无效|超过.*无效|超.*部分.*无效)',
'W':r'是否.*工伤|认定.*工伤|确认.*工伤'}
def screen(d,c):
    flags=[k for k,v in terms.items() if re.search(v,c)]
    if flags: return 'yes',flags
    if re.search(base[d],c) and not re.search('不详|未披露|不明|其他|另诉|等请求|未列|未载',c):
        return 'no',[]
    return 'unknown',[]
def main(rows):
    assert isinstance(rows,list) and len({r['id'] for r in rows})==len(rows)>0
    out=[]
    for r in rows:
        assert set(r)<=set(['id','domain','claims','facts']) and r['domain'] in base
        y,f=screen(r['domain'],r['claims'])
        out.append(dict(id=r['id'],prediction=y,signals=f))
    return out
if __name__=='__main__':
    print(json.dumps(main(json.loads(Path(sys.argv[1]).read_text('utf-8-sig'))),ensure_ascii=False,indent=2))
