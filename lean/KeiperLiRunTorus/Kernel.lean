import KeiperLiRunTorus.Core
import KeiperLiRunTorus.Data
import KeiperLiRunTorus.Weights
set_option maxRecDepth 100000
namespace KeiperLiRunTorus
theorem ok_kernel : checkChunk weightsRev rows = true := by decide +kernel
end KeiperLiRunTorus
#print axioms KeiperLiRunTorus.ok_kernel
