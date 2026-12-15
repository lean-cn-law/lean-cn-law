import CnLaw.Kernel.LegalModel.Attributes

/-!
# 名称序列的连接形式

这里只识别名称提及，不由名单推断合取、析取、行权或制度含义。
“实行”“负责制”等规则内容不是名称之间的连接形式。
具体法律中的名称及其解释由专题词表登记；解析不修改官方原文。
-/
namespace CnLaw.Semantics.Shared.NominalLanguage

@[legal_auxiliary "名称提及的有限连接形式，不判断法律逻辑关系"]
def joiners : List String := ["、","和","与","及","或"]

end CnLaw.Semantics.Shared.NominalLanguage
