# 《网络数据安全管理条例》第十五条：国家机关委托建设运行电子政务系统与政务数据处理

模块 `CnLaw.Semantics.Economic.NetworkData.GovernmentDataEntrustment`，命名空间 `CnLaw.Semantics.NetworkData.GovernmentDataEntrustment`。

本专题依据《网络数据安全管理条例》（国务院令第 790 号，2024-09-24 公布，2025-01-01 施行，已入库 `network_data_security_regulation`）第十五条，核验国家机关委托他人建设、运行、维护电子政务系统，存储、加工政务数据时的批准程序、明确受托方权限责任与监督义务。

| 核验项 | 合规判断 | 主要定理 |
| --- | --- | --- |
| 国家机关委托他人建设、运行、维护电子政务系统或存储、加工政务数据时，经过严格批准程序、明确受托方网络数据处理权限与保护责任、监督受托方履行网络数据安全保护义务 | 非国家机关或未发生委托时不触发；触发时三项均成立才合规；任一明确否定即不合规；事实待核保持未定 | `art15_exact`、`art15_established_iff`、`art15_negated_iff`、`art15_edges` |

模型以 `FactStatus` 记录主体、委托触发与三项要求；「国家有关规定」的具体批准程序与保护责任内容由外部依据核定。
