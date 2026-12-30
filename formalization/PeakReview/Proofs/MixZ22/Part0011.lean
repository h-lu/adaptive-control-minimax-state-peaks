module

public import PeakReview.Proofs.MixZ22.Part0010

/-! Mixed root zero, proposed leaf ranks 20408377 through 20430399. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrlrrrrlllrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x792e790e8d9b36273a1b39c1b396359b362359b380e96ce335b4366d16cc366c5ce274e6d10f1d66cc1b4e335ad6072b8d9b16ce203b358769c1ae71ce0eb6366c07a3b3583671e1cba673807663ccd60ed360e7661ec3b35806cf2634e751ba1b39074f0cece1d1d9b0ec0e65da6c3b0366b85b26e2d1b713721b36366c2dc70d9b85b23a6d35b09cdc4039c71b8d9c1ce3706b64f287663a39d9c0f239b3626d691b46ce539b362367301b3c366ce30d66cda0d9c6cf41b36366c0d3b3587a7072e6730ed81e3b360d9b19b35b01d9c3b3583cce7039d9c1ae3b3580733371b180
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d66c3ce0f3398769b603c759b06cccd733603b3359ac1d9c1cf23c7666b00dc6c67366c4dc35a0e7179c38ecd876072bb38741cd8b93658db26e436c6d85b27362e46b62e6d136c80d9c7a1ad9b41b368ce71b81b3358cdb1c6b4399ce16d35b0c1e6730eb6366c0da71da1b366d036671ae67306cd6336c71e01b369878ce6366e1c6e3630ec678c769ad83b0d9b61e0359c731b8b4e58dc9c036786cd9c61b34e70738d9e0d9c6cd819d99b0f30d6b61d839d66c1b38b5b40ecc759b079873b30e759b00e666da4e3073666b139cce708d9d38366ce31d371ac61b369d0336c71b4761cd8b986ccd98b9c4d9cc5b21cb99b0ee0d9c66b60d9c66b5a1acd62e71c06b40
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrlllrrlll part_llrlrlrrrlrrrrlllrrllr

theorem part_llrlrlrrrlrrrrlllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7ca2be742f2d66c1e61e8ece366c074b9e407579c260f48
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrlllrrll part_llrlrlrrrlrrrrlllrrlr

theorem part_llrlrlrrrlrrrrlllrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ec4ed8e70d6e0dc60f670f239e1d6703cc0eb4796e1872d99b31b35b0d9c0ee367a0d6e8371b8d9803ad8c6799ad0eb63a035a6d1cc6ce68d9c17a3c26cf0d9cbc0d9b1b360e71b3c1b38d9b03a61d33369d1b0b6d1359b358c74e99ce11b36a741b3667835a6cd630d9b36a061ab662e4e669acd86ce39366d813a57333a7468b641b366366c3a3970dc6e367072dc1b2e668e5738d035a6d1cc6ce68d9d05b98f09b8f4366ccf035a6e360dc6e3d81b3740d6a740e71a6cc5b26b6370db831ab998b64d69b4731ace68d9d05b4f080
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrrrrlllrrl part_llrlrlrrrlrrrrlllrrr

theorem part_llrlrlrrrlrrrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrlllrl part_llrlrlrrrlrrrrlllrr

theorem part_llrlrlrrrlrrrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrrrllll part_llrlrlrrrlrrrrlllr

theorem part_llrlrlrrrlrrrrllrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d3336b527918
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlllrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd9c760d66e0d9b4ec8371e86cd9c7606b53786c0ea70ecd661d1d38ee0f381b38f0eccd9836766c0759b0cd6cd8790d6759c1b363b0ecd9806db1372339acd989b6c46e40d9cb9c4eb21b3c986cd5ae1cb9c436764f2067339b0f43b0d9b19d83a5e38c739c43b1c77079c1acda8f43b81b35b360e763c30366d38c0
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlllrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x766c3d383a67670766c6b6039761d9b06bc3a71d9c03b31e8769c1e3ace0dd8771b00e7339c26f21ae474e71b8639d6c236764e0397b1c2ecda11bccd9d046cd6c338db168d9cc5b272d90db1b1ad8761b363386e8d9c2e71b0e67316e203666c7686b5c6ce06e35c33b1e1b36072cd99b1da0ec9b38d98c1ce3b383b36366c0d66b1da1ccd71b380d7874e3b3a072d4d99ac76806e4cd9e9386c1e70bb13b35b06738db0e0f25e709d9b1b360cd6cdc183659cb1b4e1cd8b4d963c5b26d00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrlllrll part_llrlrlrrrlrrrrllrlllrlr

theorem part_llrlrlrrrlrrrrllrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1acd8ed0d6e35b0371ac678e366c0e59cd8db0ed0753666cc60e5e70766c6d81acd8ed0d6b8d9c06f0e9c7703966ccdb0ed00dc99af270d0ee1762766d0ce66e186bb84eb639b05d9b0c1b2cd63670dc59b2c6b64d80e71b866cda370762dc61cd9b384dad886ce36633c71b360e71b866cda3703b26ccd98c7366ce181ad878b639c6c66ce30ec5e2738dc38e71b183671b1cb363980d9cb993b21b3c91acd8f26b0d9d93c819cd8db0f0ec366c67835ccda1d8b9c43b1c6cdc1e706d368f0ec1b3633b360d78e30366793306cb668e5764e342d9b166e2d1b64dc86ccd98cf0d9b858e73a26d906b40
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrlllrl part_llrlrlrrrlrrrrllrlllrr

theorem part_llrlrlrrrlrrrrllrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrrrllrllll part_llrlrlrrrlrrrrllrlllr

theorem part_llrlrlrrrlrrrrllrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab662d6a4d9ad936c86cf2706cdda1ad4366d4f2063a59b33668e999d938e430eb52675ca4e0e669b3a36174d39d09ad3761bb40d9b36a0d9c6cdd81b33674c0d6a6d41ab662d5ca4e566c6cb35c8d86d4ec8f270de1b1b64f2061d2d99b344dad48d738d3671cc275ca40c
  decide +kernel

theorem part_llrlrlrrrlrrrrllrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrllrlll part_llrlrlrrrlrrrrllrllr

theorem part_llrlrlrrrlrrrrllrlrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b999b938c4dad48e635a9d16d6c4db2398e6ce26d9ac46d3826ae666d938c46d693a0
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x79c6cf06ce366c1ce38dc6ce03d99b360e8e7986b8eb3603c973cc03c9763b381e46cd9c70e9b8d630d9b53b20d9e86cd9c781b366d407a4b96b3661dc1b38d6c3b06cd8ced8371ac5ce360759b0f30e5b37077035c759b06b3633ad800e5b8746cd9c35c8db1b81ae71ae5873539a1ce8e70dc6ce5806e367a0d6e8371adc0d5b31ab9c43ace19cf2359d9c074b9e41cd9c4e6b3662369b0d72c7366c4734dc00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x792e7660f2366ce31cd99ac61b369d06cf0d9b38c366c7380e96b59b30ec3671b47836719db06cd62d703b361d1cb66c3b078ecd836719db003b361e7072f30ecd8db01cba3b35837873399b80798ecd83d3839d9c1cbb0ecd807399ce13788d723a6ccd631ce673846cf2701af4e1766c23ec708d9b4719b8b1b3662d9369721b638d6c3b0d9b1c70d9c6cc5cce1b398b640371b386b706e371b306ad9357321d9c2e71e5ce03ce835b389cd9ac46d3a1ae58e6ce239a6d01b3671d8359b3630d9b3b20d9c6cd9c7606b371b03a4eccd619ccd9b0f381b38cf3398366c675ac07670bb335618e79c1b38e3b339806da4f2339b3589b6c46d00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrlrlrl part_llrlrlrrrlrrrrllrlrlrr

theorem part_llrlrlrrrlrrrrllrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrlrll part_llrlrlrrrlrrrrllrlrlr

theorem part_llrlrlrrrlrrrrllrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36358b970d9c6b61b31b2d98e65ce340e669b38d85d34e709b3c366f0366cda0dc6cd741ad9cc0d6a75035a5b36274b666cd11b2d9ce1ce13ce33671c8835ad1d5b074b66c6cc6ce639c06ccd8d98e3974371b386b706e31b3399a3996ce3901acb8d6c5b363588d5e2d5cc86cb67387386035ab0
  decide +kernel

theorem part_llrlrlrrrlrrrrllrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrlrl part_llrlrlrrrlrrrrllrlrr

theorem part_llrlrlrrrlrrrrllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrll part_llrlrlrrrlrrrrllrlr

theorem part_llrlrlrrrlrrrrllrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738d359b1cc2d9a6cc6cd8d9b04d5ccc5b34d67308da5b3399a26da90d969ac6d9386e2d9365c8db26d905b36366c366c6b360e86ce33966c730b669b386cd8d9b046cda62d9c731b2cd636704d6ccd99a20
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e4cf19cc6cd8e367187633c6366e1d86cd8e03d6a3b40eb91d91ccd8d9c66cb0ec6731b8d8f0d9c607ad1d680f317a70eb3683cc1ed3861b3636c3c39c6e0dc6e19b8d83ab616b6366c31e4d9b460da71d686b66d06cda3c3671b60738d8cdb1b1b3983b26b6366c301f16c6e36336718762f13cd871ce36301da6d833b3618d6ce367076741b3a366e0ee03cc5d9b0c7671ac3e30e5b8dc1d9b40366c5b386cb64737136c86e35c336c6c366c5b360f26cdc31cdb103d45b363966c399b1b38cd9600
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x75c8f2399b1b38ce5878ce6366c71b38c0f5a3b40dae61d721b363966b0e66b1b2ce581eb475a03b3b0679b0c6b5c6ce0f3839c6cdc1dc0798bb3863b3636c1e46b71b83b3807362d9c365c8db89b64366b619b8d87362d9c1e4d9b139b881cb66c72cd86cd8d9c672c06b63371b18da6d86d8761b36336c0ecd866b70c763c366b83b8366c761d80d69b1e4c6cb64da36c9e40eb47686cd8d9b0d9b1b3600
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrrllrl part_llrlrlrrrlrrrrllrrllrr

theorem part_llrlrlrrrlrrrrllrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrllrrlll part_llrlrlrrrlrrrrllrrllr

theorem part_llrlrlrrrlrrrrllrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7a4ce4d3a56d33731a26ea51a8
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2d9d8f0366e360d6e86b740d6a6ae660e791ec3acd81b8f437872f301cf239e46e8f406cd6b27690d9d30d9ad635ac86cdb27900d69ba474c6b70e72369d071ce398db1b383a1b38eb435b3a367039786d8e8e673a0359acd8ed41d9371b1c0d761d99b06cd8eb43973b0d9c06f0e5d98359acd8eb500d99b34732ec9c680
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x733d1d9c0dc6e8f40e66ce0d9ad936c86cf2706cde1ad90d9b4f203c9796cd83cc1f246ce368f0e66cdc0dc6e19b368db036c9b3636c3c1d935c6ce860e6756c1d6c6cd81ae363d0e71b35c06b8da71d6c0d6c9b38db0f003761e71b81af0d9c756c06b375ac1ad701e8ece0dd87ce03747b06cdd601b33668e669b64e3981db1b0e8ecd879c0d73a367076c6d81b4e3ad83b3680f2766d074759b0f30d738dc1d6c6d80399ce1736361e4d987366e137906ce8d9d83366d1b360ec9cd8e0ec9ae367431cd9ce100
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrrlrrll part_llrlrlrrrlrrrrllrrlrrlr

theorem part_llrlrlrrrlrrrrllrrlrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b36366b1b0d9b51d386ec3636740e70d9c761ad9d1b381b363c3b1c7336701acd671da0ea6e366381ec3acda0d9c761ad9d1b380de1cbb06b359b1da01b98cd9da4e1b40e99a6ba4e8d85ccce67227535b1cd8760ec9b370c366b6713b483a786d8e399ce0764d6c7361d81d4dc6c70e9d9035a9d40
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrlrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72ec3b8d60de1ce3ad80d9ccec1ce9e03c767072ec3ce3606e3d0d9b38ec03666cd1ccd36c9c7303b6386766c3b07671b383b6383a71cce70766d01e4ece0cecd8791ae71ae0ed8ec01b35c2dc6c3c5b239b3709b690d9c6ce19b368db06ce70b9b1b0764d71b38639b37080e6ccd8ed079371b3861b35ae26da41bc3a71d6c0ea6ccd8ed0366b5c35b881ad4d6a1cb66c3b0d9c7361d83667361da1ae6c1b8dc339c6c0ed35b079c1ccd9b83b07638eb60ecda0d9b47687339b00e6c9b91b91e4d939b235e4e00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrlrrrl part_llrlrlrrrlrrrrllrrlrrrr

theorem part_llrlrlrrrlrrrrllrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrlrrl part_llrlrlrrrlrrrrllrrlrrr

theorem part_llrlrlrrrlrrrrllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrrlrl part_llrlrlrrrlrrrrllrrlrr

theorem part_llrlrlrrrlrrrrllrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrrll part_llrlrlrrrlrrrrllrrlr

theorem part_llrlrlrrrlrrrrllrrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce35a35cd8366c66cd83666c5ce36873362d9b460f3361da6d81b38d730d73606cccd73360d66c5b38d680d7330e66c6b633671872e63cda1e1adc306ce34d966c74c0d9b16cd86e2d91ad2dc4db21b4d6c3371b8366c5b360e67385b368c74e6c41d1b363999b0e66c6cd8cd9983573340e6ccd89b66cc46ce986cd9c639b33588e71b81738e3c36c5a3666c5b26b62d90d6b61d8738e8f06ce2d6d0d9b16c836a1b6938d39cce626f11b42d9672c74b4d87362e4d9635b16c9d2e410
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7362d9c365c8da5b26b64366d866cd87362d9c1ccd98b9b135a5b883a366c6b361b3636719cb06ae660d966c6e4e1b2e4d968db26d905b36366c366c6cd83a0db49c66d6cc4db48d85b2cd63966c37169b2c6b62d9396826ba662d9c6c72cd8d9c10
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrllrrrlll part_llrlrlrrrlrrrrllrrrllr

theorem part_llrlrlrrrlrrrrllrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cbb18ecd8e6366c6cd80e5e66cd87303a4e99ccd8d9b19b330ec6731ad8f0d9b181ed1c0f666b0ed3839c6b9879b0399c7666cc1acd8cd9c6b980ece1d1d9ac3b4e078ecd836671d99b30075c9e70bb861af31e706074bcc769b41d0f98c35b1b619ccd86cd8cdc6c1d3398b69ad86d0f173621b38e6730ecd8366d1c738dc0d9ac66ce35cc1cce70b69ad8603cb635b19b330f172770cd9b180357671a19d8ec33b36366c3671b3603a5d99b361ce01e49ece1e473a3c766c074b9e40fcc4c3e66cc3b6360d9c733986b66d03671e1ad9c6cc1b36336c71ae603b361e61e71b0eb636078eb360d9c786b9c6ce0079789d9b60cee1872f31d9b0600
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrllrrrll part_llrlrlrrrlrrrrllrrrlr

theorem part_llrlrlrrrlrrrrllrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad4b4dad26c6c7399b136b988d7304d5b3372623d26723a666d3a345b89cd66c639ccd88d9d383672e1b3666c61b366d031ad98b9367a4e1b473a67313790d9cc11ad5b313d23ae649c0
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x771b386b61b8d83d98e8e71d9c0f20f25b3d0d9b8366cda0d9c6cd741b3367301ecd876c7072eb60eb6366c072e8ecd8366c66ce3ad01d9c3a3ccd876c6c0f1d9c1cbb0f33600396ccd8d9b61e079c6cf0738d9b06e371cc06e36c358d99ce34738d3671cc0d73c866ce5e0e6cd8c366cda836786ce5d81acdc6c00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e4b6786cd9c61b366c1b38d9e0d6ce603d9b0ece0e5cce61da6b6035c766b06cd8ce6733980ecc766c1d9c1cece0d74766b0039e1d9c1b8dc7a072dc1b36c9b643674e0d9bc36c86cda74074bb38743d236c6d1e1ccd9b06e370cd9b1b81d8b66c6d8783c9b8d70c1cbac3b6366c0d66d1e1ccd9b80d9b19cce673075366c6d87800dc66b1b33668e71a6b63981e7433672e1cd9b186cd9d06ce3672e0d66cd806b75c0d9b8d8371b361adc0d6a6ae6439e47b0ecda073b360de1aec073c8e7478ecd807399b13790d9cc39b3631ceb11b3a9c00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrrrrl part_llrlrlrrrlrrrrllrrrrrr

theorem part_llrlrlrrrlrrrrllrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrrrl part_llrlrlrrrlrrrrllrrrrr

theorem part_llrlrlrrrlrrrrllrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrrl part_llrlrlrrrlrrrrllrrrr

theorem part_llrlrlrrrlrrrrllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlrrrlrrrrllrrl part_llrlrlrrrlrrrrllrrr

theorem part_llrlrlrrrlrrrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrl part_llrlrlrrrlrrrrllrr

theorem part_llrlrlrrrlrrrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrlll part_llrlrlrrrlrrrrllr

theorem part_llrlrlrrrlrrrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f9453e49f2797621e5b8741be23b34766d8780ece1ad69c770c072e6f88767007a5e746cd9c1dc0fa487a40
  decide +kernel

theorem part_llrlrlrrrlrrrrlrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ebcc5d9c3a0f98866be38676c760c766c3e3839c761da7601d2f8e18ece1d1ae8f8e00f68e81d2e798733a3ccd81ba363578738e81ce3ce0d71ba3580ebe385d9b08f5ce083a5cce9d81ae61bb0d6cd983697878e3b03a59b363b073780e674799b06ec35b3606cbc39c760e966bb007cc5e709d99b30ce66cd861af313ccd85d9ac3007a5e633b361e41f31833cb9b1c3b07d24792e79c1bb0ecce606ec358d978738ec07339e703671bb0d603cbce1766c235e6738200
  decide +kernel

theorem part_llrlrlrrrlrrrrlrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ae7a43c8e66ccd8d6371b8d87701e791cece06ce371cb073c8dc6ce01b5b0d8d9a6ce361b38e9c371b1b3a035ce3a1e46ec3d0d5e1ce3b0359bad83780d9d9c1bb0f41ad63c76706eb6001ace356cc3ce34db1cc0d671b358d8d9b0d9d3c1b386e8d9d300d9d1cc6ccdc1b46e70f0d5ccc1b8d70da66ce9d80d9c6b60d9b1acf2361b38f263786c753c801e5d88eb70e839c6ccd8d98dd1b8d873701e791ba386ceb1e6738073c8dc6e3803b3479b61e075ba1add06c1ad8e356cc35ce34d6c730359c6cd6363699ae0d9d8f06cea1ba371b000
  decide +kernel

theorem part_llrlrlrrrlrrrrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrlrrlll part_llrlrlrrrlrrrrlrrllr

theorem part_llrlrlrrrlrrrrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7c9d9b07b861cf30eb1e761e076dc1b8c0792e71d6700fcb99c3c87a43a0
  decide +kernel

theorem part_llrlrlrrrlrrrrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrlrrll part_llrlrlrrrlrrrrlrrlr

theorem part_llrlrlrrrlrrrrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f9453f453d4ece343b986eb40f29d3b9c0373cc8780ecde0d8ea74ee607a072b69da3d81b4f8706dda0da7a3c07671a36e7035b66c1af3603ca7671a1dce0d6e800fa29e53b37a0d8f29d3b9c07a00fc53b4f319dc30daf310741f140
  decide +kernel

theorem part_llrlrlrrrlrrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlrrrrlrrl part_llrlrlrrrlrrrrlrrr

theorem part_llrlrlrrrlrrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrlrl part_llrlrlrrrlrrrrlrr

theorem part_llrlrlrrrlrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrll part_llrlrlrrrlrrrrlr

theorem part_llrlrlrrrlrrrrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d368e639b1b0b66ad1b3586cd874367269b39c385ad6935b48e635a9ab5b11acd682395c96eb0dae8369d90e766b06e3683a1adb327724726d7436cc8ec9c10
  decide +kernel

theorem part_llrlrlrrrlrrrrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3a366d0d9c6cd8399b3873636c0d99b3634371ad8761e50de471d8f4d39c0eccd8d9b1e01b53a3b1e1e670ed8cd98073a39e470d9d8f33c01d2d5b3135ad23635b16ccd989cb66738d11b9383ab49e466b64ead88f240d59b3686b62d359ac61b34d5ca1ccdad836669ad34366e1acd606b661b3a39371b1ce09b338ec399b19b33635a3a0d6b39986b6c6e1b46d8e6c39d01ce38e8dc6ce61d8733371c6c036696b26b62d99b3446cb9c786b6983596ce398d9ce0e80ec71b36368d6b41d9c66cd83b36c370d9b03ace66879b1b86b986d8db0dc6e006b38d9b16ce383ad4799b36306cb9c66b99803999ad6a4dd2361af4940
  decide +kernel

theorem part_llrlrlrrrlrrrrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrrlll part_llrlrlrrrlrrrrrllr

theorem part_llrlrlrrrlrrrrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d38cda6d1b0b96a6e46c6b396c8d9c1356b317334d749b1b08dd64ed48cdac7664764c275da9290
  decide +kernel

theorem part_llrlrlrrrlrrrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b363659b3630d9a6d4366da1ab3661b34d9a0d6a3671c9b8e39c136671d6b06cce3666e34738d8d9ce01b3366c2d99d0d6e1b706db06b535733406b2d535a5b33623578cd5b21b2db1cc73a181d8f34d83b36366c780d9c71d5ccc1b38d99b8d1b38e635b1ce00d66cd2d6478f333660d5e2d5ccc01b33749c68f4a0e59b29ad46d3a1b2d366c63966ce235a9b41d1aba649ad98b669acd84da5b33662359d345b363670d9d31b38356cc1b4ba71a6ce39870396b526b91b6673344ed483666cd16b3589cbc62e71b1b363611ce8e3a3746ce61dc1cccdc71c0d674d16cd8e70d9cc6ce0d5b301ad2d96c4da5ad48d65b38e6367383a1b66733440d6c90
  decide +kernel

theorem part_llrlrlrrrlrrrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrrlrl part_llrlrlrrrlrrrrrlrr

theorem part_llrlrlrrrlrrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrrll part_llrlrlrrrlrrrrrlr

theorem part_llrlrlrrrlrrrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7670d74ba62e747387700f49e791cf88e1adc03ec61d99c1d9b13b8dc369d0e71b3680e66d98e8db870e974c3b1e6c781ce376079c00
  decide +kernel

theorem part_llrlrlrrrlrrrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7a5cc5e70c3ccd9bc8e0ec0ece366d0ec359a6b83b31c7381e76874e5b360733b1c35ae30738e76839c74dac01d2eaf11d99c1d9b0ece39c366ce03a5ae798366e8de036c6b7401d8cd9b1ad87583b3398766e1b306b59ccc35b6370d730d9b61ce0073a3a7b187719ac0ecc71e671cce703b33b0d9b86e36000ecc9dc6e1b4e86e366c072e99d8ecce06b3399d98eb601b5cecc01b8e70b5c9ad691b46cd9a360ee1e1ad8ea3a4dc6d1d3a037662ec76701ac6ce35a3b0d66d1b3636368366c5a9b2d6c43ac71b5b0e5ad06b8cd9ccc0f1e719b306af1c6ae6606ae671a3ccce621d8f0f363c1db1c6ce80dd86b71c6800
  decide +kernel

theorem part_llrlrlrrrlrrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrrrl part_llrlrlrrrlrrrrrrr

theorem part_llrlrlrrrlrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrrl part_llrlrlrrrlrrrrrr

theorem part_llrlrlrrrlrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrl part_llrlrlrrrlrrrrr

theorem part_llrlrlrrrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrlrrrlrrrl part_llrlrlrrrlrrrr

theorem part_llrlrlrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlrrl part_llrlrlrrrlrrr

theorem part_llrlrlrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrl part_llrlrlrrrlrr

theorem part_llrlrlrrrl : start.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrrrll part_llrlrlrrrlr

theorem part_llrlrlrrrrl : start.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7a9354dc55bd0a8d6a56ab99689b5b314793a2aeb51b56a150
  decide +kernel

theorem part_llrlrlrrrrrlllll : start.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cad69d23a4e9e5b1873c8738f47069ab50d6ad687c3a1ab9c33668396b51d3a3a84
  decide +kernel
