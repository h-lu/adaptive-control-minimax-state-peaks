module

public import PeakReview.Proofs.MixM4.Part0058

/-! Mixed root 4, leaves 1158701 through 1178646 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrlrlrlrlrllrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad634b66c6cd86c4d9b16b3668c8d9b1ad85b34d9a3c70c6cd8d5b1ab44366c696cd8e6c349d32d69b34646b358b666cc731366c5ab663620d9b1b361b32da70d6ce074d9b1b3606d3639c369b1ce06c6ce6399cc36c6d8366d1b3686cda366d06d8db036738738733a63666d30ec70369c1b38d98d66c35b1b3635b03671cc6cd8e70363666c6cd8d9b0db36074d9b1b3606d363670d69b46d360730366c6d362739b06cd9b1b2d83b81b362db19367362366b46cd8d6c26d9ad01b35a32d9b1b3619366c5b3632356c6cb516cd8d9b0d89acd68d5a9ab510d69ad19b36365b0c73369ad186c6b3668d2d9b1b361b1366b16b4d9b0c80
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0eb60d9ac35b19b3639b0c72d9b1835cc79c1b587366c3ad8359ccd03672e53686ce60d9b1b389d366c6b606b4d9b1b360ead9a06d3671b362366c6d8d87366c6b601acd68e65a9ce2d90d6b1ab4d9681b35a6c366c0d5b29b2d46d8b65366c872e6c4dc8d395cd8c9b2e506d8d69ad83b0d68e9ad366c1e1b360d9ac6d3626e6c1ad1ad8d9b1b60ed8359ac0d9b1ad80
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrllrrrrll part_llrlrrrrlrlrlrlrllrrrrlr

theorem part_llrlrrrrlrlrlrlrllrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36365b0d5a9b2d44d9b1b2d8d96c83669b361b4e369c3665ad3607366c6cd80d9b1ad85b34d9b0d89b358d6c6ad446cd8d9b0d5b386cb586366c6cd8d96c0366c6cd87319b4cda6369c6d3839c26cd8cb66c6cd8691ccd3699cc36c6d83935a6d1b6386b5368d9a6c1b3636c1c8da6d1adb069b398e66cc3b1d8306cd8d9b0e70da71b4e1b32da6c1ce0d9b1b1b36366c360d8e6731cce61b636c1a6b4da369b0d69b46b4da0d9b1b60c6b935c8ce66cc6d3369876386036cd8787689b35a6ad43b0dacd68706b635b0b5a6b464e6c6d362366c6cd86ae6365a89b36366c6cb6035a6b45ad366c326cd8b6c646cb6365b23669b361b1366c6cd8d5b080
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b632d69b3619366c5b8a35b1ac5ad366c326cd6366b44366c66cd8d6c31cb66c46c6b632d9b1b3619366c5ad8c8359b346cd8d6c1d9ad06d9a6cd83d41b36396c3a6936c6cd8d96c0d5b346cd8d9b075a6cd01acd639c5a9ce2d4359ac6cb4d9681b369c366c0d9b89b61b366d0ec1b2e539b2371b3626d81cb9b136c8ce56cda29b2e50dc5b35a26b6466e335a6b6136c8d80
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrrrrl part_llrlrrrrlrlrlrlrllrrrrrr

theorem part_llrlrrrrlrlrlrlrllrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrrrl part_llrlrrrrlrlrlrlrllrrrrr

theorem part_llrlrrrrlrlrlrlrllrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrrl part_llrlrrrrlrlrlrlrllrrrr

theorem part_llrlrrrrlrlrlrlrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrl part_llrlrrrrlrlrlrlrllrrr

theorem part_llrlrrrrlrlrlrlrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrl part_llrlrrrrlrlrlrlrllrr

theorem part_llrlrrrrlrlrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrlll part_llrlrrrrlrlrlrlrllr

theorem part_llrlrrrrlrlrlrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3636c3a7436c7618
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d33698d9b16b4d839ac735c1c8d66cd1b2d8d65b20d99c9b4cda61b362d69b4369b16d3621cd9a6ccd80da6c731cb6369b06d8e876a39b1b60e61b363665b30db31cd61a1ad368d69b0da6c5ad368399b1b4d86d38d8ec66c1d3835a6cd1b4cda6366c5ad3600e7169ce2d1b36366c2e71366c6cd85ce21b2b53656a35b1ad917389ad8d6c8b9c40e65b275a3d83b1d0bcd876384793a3d68eb41d8e85cbd83b1c21ab53656ca3aa6cad940
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b35a369ad86cdb0366c6d83c768f0763c0da6c6c7336369b06cd8db06dad1d6836c740e5ce26e474e4f41d8f0da399ce26d906cd69b0d9cc1b8add3b04d726cf1d0ee035b1ad35a1ad359ac0d9b1ad81ad368d9b26c35a9ad1b2d3683666c6b64da1cce3636e19ad06b636c0366c7368dc1ce39c1ad8da6cd86cdb03c75a3d01cce9c39c74e0733371c8db1b3986cdb03673687360d9cf0735c1b4d9ab439b606cd8db036c9b1e31b4da36c9b41b3698d9b06cbb84d6c6e70f035a6b3586d366b035b1b600da6d16c9b4da2d91b35a366c2db1b61366b46cd685b636c21ccad4e715a8e5b1ad916d8da26cb6365b22db1b440ee5c8be8f41e3c11d9978e70e70875728ead940
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrl part_llrlrrrrlrlrlrlrlrrr

theorem part_llrlrrrrlrlrlrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrl part_llrlrrrrlrlrlrlrlrr

theorem part_llrlrrrrlrlrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrll part_llrlrrrrlrlrlrlrlr

theorem part_llrlrrrrlrlrlrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d8d69b0d69b46b536838d66b1acd1ab4d68d5a6b41366c6ce619acd8d99acd08d9a6c6ce361b4d8e71a6e066cd3668d69b1acd826b358d99b30cd9a6b358435a6c6b4da1ad368d6a6d06ad4d68d5a9ad43671b16ad94d6a06cd8d9b0da66d31b32d69c06cd8cd9b1c1b2d35a39c726d83569ad46cb64d6c83c6d8365c9ab472e4e586cae71356c8dc5b589ab9063699b386d335a706c6b36399a35a6b46ad35a0c0d6b1ad60d66c6b4d359a1ce26b5a3706b4d66c359acd836c1acd8d9a367172d360cd9359b1ad34d69a1d388d69a6d3472b53968d96a6d06ab598d55b3486b359a8d66b3601ad356a356a6ad418
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cad2e56a72d0dd15ad16d68b7135c88e35a69b31ab5a3969b41d236c5a9cd1b39361d62b694db16a35a6b64729b63606d66b0d56ac1acd39a69b30d66c6ad35980d5b274f0ad5ad191ab537166e2c356a7638b4e71681ad68d6b0746cab5a8e5729b2d0dc56a5ada2b9d14d9b17283986cd3666b0cb59acd853b15b628d5a9acb545b3668a6b365b0e50da66cc6d38da6c1b86ad366356a6b4d831b39c38d69acd6119b3364d9a6c6cd8d8362d66b1ad3635a6864d5ad1b4b645acd66c283ab5b451ad2d5a8d696ad48366b46a7346d8db0d86b356a2dac5366b46a3669acb5874a6d8db01ab4b5a6b0d55cb4d880d5ca6e2cdc586e2b71636b46cd5a85a6d68d69ab50b40e4
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ace7169ac36738b4d60
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b35a366c2d366b46cd85a359ac6e2cdc586b358e65a732d05b89acd6371672c359ac732d365a0b710d9b1b3616c9b36366c2dc46cd8d69ad0d5a6b358336b46cd684d9b1ad35a1ad359ac19b5a366b420
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cb6365b23669b361a4d9b1b2d9356c8366c6ce61b38b66c4d95b3621ad8d9b1b3980d6c6ad16cd366c349acd68d69ab511b2e6365b4c365b31b2d984d9b1b2e6355b20366c6ce61b16d33698da71ad360d1b3632d9b1b36146cce63699d3839c2d69a6cc6b535a3969b068d6b61ae45b34d99ac286ce6399b30d8b69c6b4d86ccb5a6d06c8d9b196cd8d9b0c8da6731b4e369c1b63b066b5368d96a6d0d6a6b46b6535a0dc46ce70e633699b31b4cda70710366d35a1d8759b34386e35a9ad436c366cd8d9b07606b635a2d9b345366d1b362366c6cb61b35689b3636ad0366d196cd8d9b0c9b362e6c51ab6356c2d9a6cd864d9ac6d8d5a880
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8ada6b4539b16ca359ad16b4d9b0c9b362dc50e6c5ad356c272e711a6cd68cb66c6cd864d9b16cd8a0d69b361b63561cd9ad06b46cd366c366c6cd836b4d9b036673306cd8d96c3566ad44db1ad356a0d68d9b1b361b398d5b3074d9b1b3606cce6606cd98d6c0e5a9b46ce7136c1b2e535b2371b3626d81b2e7135a2d95b368a6cb650d973689ad916e2da6b44d6c8c0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrrrll part_llrlrrrrlrlrlrlrrlrrrrlr

theorem part_llrlrrrrlrlrlrlrrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b362e714d9cd88d6c6ad86b5356a26e35a6b503656cd8a6cb651ad8db0b5a6b619366c6d3620da6b456b365b09b2b651acd9b0ad9b344ec57286d35a366c6b60db360d68b66c6cd865b36365b0c6cd8ad9b345036c71b6387364d8d9ce1c1ab535a36c5a9cd0e56ca6cb51b362d94d96a03669b361b2e6365b306cd69b3606d6359a6d336983b506cd8d9b0d5cc6cb5135b1b36365b03669b361b4e35a743665ad3681cd9a6cd806b4d96a2dac4d9b1728d96c6ab591b626d8dac0d9a6cd865b34d99ac26b4d68b6b451b2d4d997322d69acd863569b4b591b6281e2b6cd871e88d9c9b1ccc6b4d96c8e5369b0d9b346d61ce00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrrrl part_llrlrrrrlrlrlrlrrlrrrrr

theorem part_llrlrrrrlrlrlrlrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrrl part_llrlrrrrlrlrlrlrrlrrrr

theorem part_llrlrrrrlrlrlrlrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrl part_llrlrrrrlrlrlrlrrlrrr

theorem part_llrlrrrrlrlrlrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrl part_llrlrrrrlrlrlrlrrlrr

theorem part_llrlrrrrlrlrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrll part_llrlrrrrlrlrlrlrrlr

theorem part_llrlrrrrlrlrlrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d65b31aad990dac6cd8d9b035a6cd86ccda635a66b4d81b5a6cd80d65b31b32d991ab5356a31b34d9b0d96c6cb641cce63699b4c35a6c6b4da1b362d6a6d035ad1b36366c0359ac7638b4ec71686b358e65a738b40d9ab1ad839729cd8e9ab0ba91ccb935b5a1d385b34d9b086b4d5a8d5a9ab9418
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad4d68d96a6b435c9b45b93630dcd68db076383666cc6b4cda61ad2d5b4396b620d9a6d86cd9b436c1b2e5366c8e71b362736072d368b95cd8a6cb94399c6c66e2d9ad136c8d072d3667235a6d1b364d86b535a396a6d00db1c6c6d9361b38d8db871b06cd8db07a8eb475a0ec741b334da6c6cc36c6d836cd8e6c1d381ab65365a8e6c5b29b3710e5cd89b91a72b9b14d9728399c75b09b3639363a6d3b0781ad359ac35a6b3581ad8db0369c6e386b4da36c9b06d362d6a6b435a6d16b64da300ec7169b63b0b46cd68d9b42dc4d9ad1b35a173c21ce2d39c5a366c6cd85d8e26cd8d9b0bb1e10366b351b3583cc9eb47a83a70b75a1ce11bea3878e17ad1d683b1d821d356a36ad418
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrrl part_llrlrrrrlrlrlrlrrrr

theorem part_llrlrrrrlrlrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrl part_llrlrrrrlrlrlrlrrr

theorem part_llrlrrrrlrlrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrl part_llrlrrrrlrlrlrlrr

theorem part_llrlrrrrlrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrll part_llrlrrrrlrlrlrlr

theorem part_llrlrrrrlrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b638ad4db1b85728d9b1b3615cdb0a6cd8d9b0af1b6143995a9b38ad46d8d8aec714e6c6c57638a0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad3568b66c6cd864d99b45ab5356a2369b16cd3668c9b2d6c6b10d66b16cd8d96c31b36359b3445b362d9a6cd864d96b35883699b4c6d38da61b1ad368d69b4369b16b535a0d86cd8d9b0cd9b1b4cd9861d3398da6730d35a6d1acd86b4d68d69b41cc3669b3619cce63699cc306ccb698d9c5cc8d8da6c6d361ad4d8da6c1a730d9b1b2d866ccb698d996cc8c3a6731b4ce61b1ad4d68d69b435a9ad1ad4da0e61b34d9b0cda674c6d33a6181b3636c0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrllrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd729d0d9b0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrllrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad9368db26c369b51b5368366c6d0d9ace8736c1ad1b39a6e0ee0d9b06b64d9cc36c366ce1b66c1ad81ad8db035a6d1b5386b5368d69d06b64da35b26d0d96c9ad1ad936836c70365b26b646b64da1ab64d68d6c9b40d6a6b46cb4db21ae535a3569ad06cd8b66c6cb618d96cd688d8da56cd366c326ad6b14359cb635a1b66b06b619b2d9a6cd84d6cd88d81b4e398da71d30d5b29ab51b2e535b21ad9368b5b29ad01b2d935b235b26b64356c9ad1ad93680
  decide +kernel

theorem part_llrlrrrrlrlrlrrrllrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab65396a365a9ad90d6c9b45ad94d96a0d9b35a1b61b19b62d69b36135b88d873635a6b439b835a336c6cd8d96c1b706b46c0d69b1b4e1ad368d72741ad368b5ca6b435b26d16b64da20d6c9ad91b4da1ad935b2369b40d96a6b711b366c4db21ad94d68d969b641b62b66c6cb61a356b628d996cd366c346cd8b698366b456cb6365b2346cad9ad146d4ad9b1b2d868d5ad6281d3398db271d30d9729ad1b2d4d9b21ab65365a8e6c5ca6ae7101b2d935b235b26b64365b26b646b64d6c80
  decide +kernel

theorem part_llrlrrrrlrlrlrrrllrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrrrllrlrl part_llrlrrrrlrlrlrrrllrlrr

theorem part_llrlrrrrlrlrlrrrllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrrrllrll part_llrlrrrrlrlrlrrrllrlr

theorem part_llrlrrrrlrlrlrrrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d3398da71cc3635a6b46b3686b535a359b41b383669b3619b4e3a6369c6d30d83669b3619b363670d9b1b383986ad62e66c73361a0da71cc6cb61b1b4d8b5a6d0d9b16cd88d9c1b36366c3369c74c6ce2da61b06cd8d9b0cd66d1b386b368d9c1cc359ac5ccd8e66c340d9d4e1b360
  decide +kernel

theorem part_llrlrrrrlrlrlrrrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrlrrrllrl part_llrlrrrrlrlrlrrrllrr

theorem part_llrlrrrrlrlrlrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrrlrlrlrrrlll part_llrlrrrrlrlrlrrrllr

theorem part_llrlrrrrlrlrlrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0cd99b1b4cd986366b16cd8d9b0c3669b3466cd8e66c31b6358d69b344399b1b2d869b32da6366c5b32361b33668cd9b1b2d861b34d9b0cda66c6d38e618d696cd366c3036731b360d96cc6ccb6646ad98d96a31b34d9b0d96c6cb641ce3366c7073363699b30d66c6b361ad35a359b40d66cd1b36366c0d9b1b1b363606cce6366c6cd8398d999ac6d333666c18d9b1ccd86ccd8d99b30c366c6c6cd8e60da71b4c6cd8b69c1b4d8b66c4d9996b4d886cd366c365b1b32e641b3639c366c73806cd8d6c0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8e6366c6cd8366c6d839c726e3986cd68d9b41b638369c6d31ad368d69b06d36369c35a6d1b4d83a7035a9b46cd9361ad4d6c8d5b26e41b2d9368ce56ca6cb50d6a6b6466cb9936c8d072d3699c8d69b46e4d86b535a35a9b4035c6ce1acd706d8e1b34d9b0e6c6d83c706ce34d9b1ce0db1b60dc6c73361b38d9b06d8e06cd8cd69ad90d9b16cd8c3671b1d38db06e3639c6c1cd8dc0d69b46ce1ad368d6c9b06b4da2d6a6b435a6d16b5368c039b1b617389b36366c2e711b35a366c2d9b1b361366b46cd85b36366c21b8e8b9935b1ae45ce2366c73617363709b36366c2d9b1b3610366b4d86ce60
  decide +kernel

theorem part_llrlrrrrlrlrlrrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36369b439c73835a6b46b4d686ce335a6b40d9a6cd86b4d8da70d9b16b4da0366c6cd86cd8d9b0369c731b4da36986d358da6c369ad1b4d606ad9a3699b31ad3636606d8d8db1b0db1b1b6360366c6cd8726ccd70d99ac391b36366c366c6ce1cd8e6c1c86ce366366c6cd81b36366c35a6b46b35a1b32da6d03669b346b4da3698da6d1b4e0366c6cd86cd8d9b00d99ab4da86ce60
  decide +kernel

theorem part_llrlrrrrlrlrlrrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrrrlrrl part_llrlrrrrlrlrlrrrlrrr

theorem part_llrlrrrrlrlrlrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrrrlrl part_llrlrrrrlrlrlrrrlrr

theorem part_llrlrrrrlrlrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrrrll part_llrlrrrrlrlrlrrrlr

theorem part_llrlrrrrlrlrlrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c2d96c9b2d91359ac5b36366c2366c6cd85b38d9c365b3826cd366c6cd84356c6ac5b36366c326b358b56c6ad446cd3668b65a9b2d44d96cd8d9b08366c7339865b4cda70d69c6b4d8326cb64d96c8b66c6cd8646d32e64da65b4e22d69b46b64da1ad368d69ad06e13666ce1b2d9c16ce98e66d30c873398da66d30d8d69b1ad361b362d69b41a3669b3619b36366c30d3699d31b4cda61b16b4da35a6d0d6a6d1ad35a0e709b2d9365b22e674c6ccda61a40
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2d4d68d96a6d90d5b29ad46cb535b20d96cda26b645b2d9ad135b231b35a6b436c362db16b4d5b09adc460da6731ad36369c1ad4d68d96a6b435a6d16b535a035b26b646d361ad935b2369b03635ca6cb46cd8b5396cd886b65365a8d9b1729b2d06cd8d9b06d2b669b3614d5ad8a3665b34d9b0c9b362da50d6b16cd8d96c272d9ad119b4cb669b3619356b58a0d9b1b3606b4da35b27435a6b46b4da0db1b60d6ca6b51b362e5365b3621ad9368b56ca6cb506d8db01b0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b535a365a9ad90d6ca6b51ad4d6836c6d8365ce26b645cad9b4539c5b286cb66c4d6c8b65b4d689ad9186d8db035a6c6b4e1ad368d69b41ce1ad4d68d96a6b435a6c5ad4d6839c0d366c5a9b2e6c46cd8b66c4db4da21ae5365a369b16a6cb66c41b36366c1b2b669b3614d5b4a3996b4d9a326cd8b6643695b36366c29ab5b146ccb669b3619366c5b628366c6cd81ad9368db270d69ad1ae713a0db1b60d6ca6b46d362e5366cd886b65365a8d9b16ca6cb506d8db01b0
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrrrrlrll part_llrlrrrrlrlrlrrrrlrlr

theorem part_llrlrrrrlrlrlrrrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d33a6369c74c362d69b46b64da1ad35a35a6b41d8e1365a9b2d45b33a63699b4c3623a65cc9d32e645adc4da36e270d969ad91ad9b13b20d9b1b609ce398e71cc2e997326d38ba644369c74c6d38e986c6b4d68d69b435a9ad1ad35a0db1c1b34d9a33699b4c6d38da61b069ccd8e66c32d69b46b993a1ad35a35a741b6384d5cc6ad45b4ce98da674c3620
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrrrrlrl part_llrlrrrrlrlrlrrrrlrr

theorem part_llrlrrrrlrlrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrrrrll part_llrlrrrrlrlrlrrrrlr

theorem part_llrlrrrrlrlrlrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad366c32d9b1b3619366c6c5b358a356c6ad45b36366c326b4d9b0b5a6b443669b3619b36365b0c6b62d69b36116cb5365a8b66c6cd864d9b1ad85ad3668a0d9b1b3619acd8d996cc31ad3668b66c6cd846cd8d9b0cd99cc6ccd98635a6cd85b36366c21b36365b0d99b31b2d984d9ad1b36365b03666cc366c6ccd9866d33698d996b4d831b36366c3366c6cd8606b636c0
  decide +kernel
