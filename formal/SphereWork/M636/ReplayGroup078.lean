import SphereWork.M636.ReplayMaterialize

-- 50 leaves
namespace Sphere.Work.M636.Batched
set_option maxRecDepth 20000
set_option maxHeartbeats 0
m636_materialize "01100111000" "bbbbbbttbtttbbbbttbttbbttbttbbtttbbbbttbtttbbbttbtttbbbttbttbbttbtt"
m636_materialize "00111001110" "bbbbttbttbbttbttbbbttbttbbttbtt"
end Sphere.Work.M636.Batched
