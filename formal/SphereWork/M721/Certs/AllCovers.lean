import SphereWork.M721.Certs.Mid0Tree
import SphereWork.M721.Certs.Mid1Tree
import SphereWork.M721.Certs.Mid2Tree
import SphereWork.M721.Certs.Mid3Tree
import SphereWork.M721.Certs.Mid4Tree
import SphereWork.M721.Certs.Mid5Tree
import SphereWork.M721.Certs.Mid6Tree
import SphereWork.M721.Certs.Mid7Tree
import SphereWork.M721.Certs.Mid8Tree
import SphereWork.M721.Certs.Mid9Tree
import SphereWork.M721.Certs.Mid10Tree
import SphereWork.M721.Certs.Mid11Tree
import SphereWork.M721.Certs.Out0Tree
import SphereWork.M721.Certs.Out1Tree
import SphereWork.M721.Certs.Out2Tree
import SphereWork.M721.Certs.Out3Tree
import SphereWork.M721.Certs.Out4Tree
import SphereWork.M721.Certs.Out5Tree

namespace Sphere.Proofs.M721Work.TickForce.FastCover

theorem allMiddleCover (i : Fin 12) : Cover false (PackedBox.pack (middleRoot i)) := by
  fin_cases i
  · exact Mid0.rootCover
  · exact Mid1.rootCover
  · exact Mid2.rootCover
  · exact Mid3.rootCover
  · exact Mid4.rootCover
  · exact Mid5.rootCover
  · exact Mid6.rootCover
  · exact Mid7.rootCover
  · exact Mid8.rootCover
  · exact Mid9.rootCover
  · exact Mid10.rootCover
  · exact Mid11.rootCover

theorem allOuterCover (i : Fin 6) : Cover true (PackedBox.pack (outerRoot i)) := by
  fin_cases i
  · exact Out0.rootCover
  · exact Out1.rootCover
  · exact Out2.rootCover
  · exact Out3.rootCover
  · exact Out4.rootCover
  · exact Out5.rootCover

end Sphere.Proofs.M721Work.TickForce.FastCover
