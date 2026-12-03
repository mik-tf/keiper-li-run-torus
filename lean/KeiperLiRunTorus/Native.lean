import KeiperLiRunTorus.Core
import KeiperLiRunTorus.Data
import KeiperLiRunTorus.Weights
set_option maxRecDepth 100000
namespace KeiperLiRunTorus
theorem ok_native : checkChunk weightsRev rows = true := by native_decide
end KeiperLiRunTorus
#print axioms KeiperLiRunTorus.ok_native
