import SphereWork.M636.ReplayMaterialize

-- 50 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "001010111" "bbbttbbbtbttbtbttbtbtbttbbbtbttbbttbtbttbbbtbttbbttbttbbbttbttbbttbtt"
m636_materialize "0010001101" "bbbbsbttsbbsbttsbbbtttbbbtttt"
end Sphere.Work.M636.Batched
