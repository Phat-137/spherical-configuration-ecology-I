import SphereWork.M734.Table00
import SphereWork.M734.Table01
import SphereWork.M734.Table02
import SphereWork.M734.Table03
import SphereWork.M734.Table04
import SphereWork.M734.Table05
import SphereWork.M734.Table06
import SphereWork.M734.Table07
import SphereWork.M734.Table08
import SphereWork.M734.Table09
import SphereWork.M734.Table10

namespace Sphere.Proofs.M734Work.MatrixBound

theorem runCovered : Covered .run ⟨30400,33334,5,0⟩ :=
  Covered.power 20
    (Covered.power 5
       (Covered.height 30771
          (Covered.height 30557
             (Covered.height 30450
                (Covered.restrict 30344 (by decide) panel029) panel030)
             (Covered.height 30664 panel031 panel032))
          (Covered.height 31198
             (Covered.height 30984
                (Covered.height 30877 panel033 panel034)
                (Covered.height 31091 panel035 panel036))
             (Covered.height 31625
                (Covered.height 31411 panel037 panel038)
                (Covered.height 32052 panel039
                   (Covered.height 32479 panel040 panel041)))))
       (Covered.power 8
          (Covered.height 31625
             (Covered.power 6
                (Covered.height 30771
                   (Covered.restrict 29917 (by decide) panel045) panel046)
                (Covered.height 30771
                   (Covered.restrict 29917 (by decide) panel052)
                   (Covered.height 31198 panel053 panel054)))
             (Covered.power 6
                (Covered.height 32479 panel047 panel048)
                (Covered.height 32906
                   (Covered.height 32479 panel055 panel056)
                   (Covered.power 7 panel057 panel058))))
          (Covered.power 11
             (Covered.height 30771
                (Covered.restrict 29917 (by decide) panel062)
                (Covered.height 31625 panel064 panel066))
             (Covered.power 13
                (Covered.height 30771
                   (Covered.restrict 29917 (by decide) panel063)
                   (Covered.height 31625 panel065 panel067))
                (Covered.height 30771
                   (Covered.restrict 29917 (by decide) panel070)
                   (Covered.height 31625 panel071 panel072))))))
    (Covered.power 42
       (Covered.height 30683
          (Covered.power 28
             (Covered.power 24
                (Covered.restrict 29800 (by decide) panel079)
                (Covered.restrict 29800 (by decide) panel080))
             (Covered.power 34
                (Covered.restrict 30241 (by decide) panel083)
                (Covered.restrict 30241 (by decide) panel085)))
          (Covered.height 31567
             (Covered.power 28 panel081 panel086) panel087))
       (Covered.power 86
          (Covered.height 30683
             (Covered.power 49
                (Covered.restrict 30241 (by decide) panel090)
                (Covered.power 57
                   (Covered.restrict 30241 (by decide) panel093)
                   (Covered.power 69
                      (Covered.restrict 30241 (by decide) panel096)
                      (Covered.restrict 29800 (by decide) panel097))))
             (Covered.height 31567
                (Covered.power 57 panel094 panel098) panel099))
          (Covered.restrict 29800 (by decide) panel100)))

theorem highCovered : Covered .high ⟨33333,33334,5,0⟩ :=
  Covered.power 12
    (Covered.power 6
       (Covered.power 5 panel219 panel220)
       (Covered.power 8 panel221 panel222))
    (Covered.power 40
       (Covered.power 20 panel223 panel224)
       (Covered.power 50 panel225 panel226))

theorem farCovered : Covered .far ⟨33333,33334,5,0⟩ :=
  Covered.power 12
    (Covered.power 6
       (Covered.power 5 panel227 panel228)
       (Covered.power 8 panel229 panel230))
    (Covered.power 40
       (Covered.power 20 panel231 panel232)
       (Covered.power 50 panel233 panel234))

end Sphere.Proofs.M734Work.MatrixBound
