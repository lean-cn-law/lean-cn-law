# Tax exemption for diplomatic agents and the four exceptions

[中文](../../../topics/constitutional/diplomatic-privileges-agent-tax-exceptions.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean) · [Mapping shard](../../mapping/constitutional/diplomatic-privileges-agent-tax-exceptions.md)

[PRC Regulations on Diplomatic Privileges and Immunities, Article 16](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495611.shtml) (`cn_02_011`, adopted and effective 1986-09-05).

## Rule and limits

Evaluate one charge at a time. Direct exemption under Article 16 requires a diplomatic agent within scope at the relevant time, a duty or tax and the exclusion of all four exceptions. A single applicable exception defeats the exemption even if another is pending or also applies. Keep the answer open when the known facts do not settle it.

Item 1 covers taxes normally included in goods or service prices. Item 2 covers estate taxes unless the agent has died and the asset is the agent’s own movable property situated in China. Item 3 requires a tax on private income sourced in China. Item 4 requires a fee for a specific service provided to the agent.

Status, timing, ownership, source and billing facts require independent evidence. Other beneficiaries under Article 20, limits under Article 21, treaties and other tax rules require separate review. A negative result alone does not establish tax liability or the amount due.

## Examples and boundaries

- Assume an eligible deceased agent, an estate tax and no other exception. For the agent’s movable property in China, item 2 is excluded and Article 16 exempts the tax. Change only the asset to immovable property in the same place. Item 2 then applies and the exemption fails.
- If death alone is unconfirmed, both item 2 and the overall result remain unresolved. The same holds if movability alone is unknown. Known immovability settles item 2 even if death is unconfirmed.
- Even if item 2 is excluded, a tax normally included in service prices can still activate item 1. A confirmed fee for a specific service provided to the agent excludes exemption even with item 2 pending.

## Verification

`lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`
