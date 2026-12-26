# 《网络数据安全管理条例》第15条电子政务系统委托建设与政务数据处理边界

[English](../../en/topics/economic/network-data-government-data-entrustment.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/NetworkData/GovernmentDataEntrustment.lean) · [映射分片](../../mapping/economic/network-data-government-data-entrustment.md)

《网络数据安全管理条例》（国务院令第 790 号，2025-01-01 施行）第15条规定国家机关委托他人建设、运行、维护电子政务系统，存储、加工政务数据，应当按照国家有关规定经过严格的批准程序，明确受托方的网络数据处理权限、保护责任等，监督受托方履行网络数据安全保护义务。本专题以三值 `FactStatus` 核验该义务。

## 模型边界

- 委托主体非国家机关，或未委托他人建设、运行、维护电子政务系统、存储、加工政务数据时不触发；触发时，经过严格的批准程序、明确受托方网络数据处理权限与保护责任、监督受托方履行网络数据安全保护义务三项均成立才合规。
- 任一明确否定即不合规；无明确否定但有待核事项时保持未定。
- 「国家有关规定」的具体批准程序与保护责任内容由外部依据核定。
