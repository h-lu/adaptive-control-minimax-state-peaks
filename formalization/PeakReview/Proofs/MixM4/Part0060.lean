module

public import PeakReview.Proofs.MixM4.Part0059

/-! Mixed root 4, leaves 1178647 through 1197852 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrlrlrlrrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad368d69b0d6a6b46b536835a6c6b4d86d38d8d9c6c1c8d9b1b361b4cda6366c5ad360369c6ce1ad9368dc9c1ab535a8d96a6d90d5b29ad46ad94d6a06ad68da66cc6b4e369c035a6c6d361ad368d69b41b63a1b938f18da6d1cd8e0d9b1b360e61b4cd98d69b1b4e0d9b1b361b33369b0721ad4d68d6c9b0d6a6b51b2d4da0d6c9ad16b64da31b36c38d8b65b89ae460e669b4cd986b4da35a6d0d6a6b46b5368039c5a738b46cd8d9b0b9c4d9b1b36173886cb4e65a36c6d85ce273636c2e710366cc6b60
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d336635a6c6d3836359b46b3686b535a35a6b41b0d9b1b3619acd8da66cc30d99cc6ce3661b1b36366c369ac6cd8361b34d9b0cd9b1b33661835a6d1ad361b362d69b41ce1b4d8b5a9ad0da6d16b4d88e7073363699b30d8d69b1b4c6cd8b5a6c1b06b4d8d98d69b46d38398d69ad1acd686b4d68d69ad0738366c73361a6d336635a6c6ce0d80d9cb53686ce60
  decide +kernel

theorem part_llrlrrrrlrlrlrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrrrrrrl part_llrlrrrrlrlrlrrrrrrr

theorem part_llrlrrrrlrlrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrrrrrl part_llrlrrrrlrlrlrrrrrr

theorem part_llrlrrrrlrlrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrrrrl part_llrlrrrrlrlrlrrrrr

theorem part_llrlrrrrlrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrrrl part_llrlrrrrlrlrlrrrr

theorem part_llrlrrrrlrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrrl part_llrlrrrrlrlrlrrr

theorem part_llrlrrrrlrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrl part_llrlrrrrlrlrlrr

theorem part_llrlrrrrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrll part_llrlrrrrlrlrlr

theorem part_llrlrrrrlrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab94d69ad0d69ad86b4d682d66ae46cd68d9ad070d68dc6786e6c31d2d39c8d9b1ad35a87606b4d6c35a6b41b63a1e3d1e826b4d8d69b0d726b46b4da0e70da9b51cdc10f1cb478e56b074d5a8ea6ab5416ae4d5d28d69ad86b4d6b0361ad1acd96c34d8dac6b4ec8783b6196b58c6cd365b0e9c4db35a0359ac6b35a1aad58d66b40e71ce0ec5c9b37138db6186b4d9b0d69b3607a8dad1d680e9c672c0e5ab51cb5a90
  decide +kernel

theorem part_llrlrrrrlrlrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4e55ca9ab50d9b360
  decide +kernel

theorem part_llrlrrrrlrlrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36396c38da6b46cb5a1ce0da6b46d35a1cf06b4d6c35a6b60e6c736039b1b36169b4da369b42d91b2d68d96c8dc6d0d96cd86b4b5a46b635c80
  decide +kernel

theorem part_llrlrrrrlrlrrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb5b0d9b18e9ad837646366c673635b0c6d8cd9b186cd35b0d9b3618db31ab5b00d69ac738b9935686b3569ad03673619cd8db0c74b6c47335ad18e9ad81d34e63a748d99b630d5ad1b36396c1ec1b4cdb1c06b3569ad0d9acd0365ad89b472d9361b3668d9ac366d8336c5b3689b39072d939a39d18db16cd626b91cb6c4da68366c6d80d9a6cd85acd689b4b66b11b358b669ad84d9b621ad8d96a2d66cd864d9b345b635a23669b3616b4d96a26d2d66cd106cd68cb59b3614d9b16d8a366c56cd9a29b362d943669b3619b36365b0c6d8cd9b3446c6b366c32d9b1b3619366b45b358a06e4e366365b626e1b64e0d96cd89ad1cb713686cd8b65396d88db16cd89ad900
  decide +kernel

theorem part_llrlrrrrlrlrrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b358b66c4e5b236c5b3627390db1ac5b3629b62d9b11b3668b66b1365b620d95b629ab51b2b714d96a1b358b66b61396c8d8db15b358a6cd8b6503666cc6b936369c1ae4da35a6c365a9ad1b2d935a036c6cd686e1b36c361b362d66d84d9b236c6b35686d81b362d9365b88d9ad1b361b36c0db15b3629b62e51b362d9b1365b36206b366723669b31ad9368db1b00
  decide +kernel

theorem part_llrlrrrrlrlrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrrlrrrl part_llrlrrrrlrlrrlrrrr

theorem part_llrlrrrrlrlrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrrlrrl part_llrlrrrrlrlrrlrrr

theorem part_llrlrrrrlrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrrlrl part_llrlrrrrlrlrrlrr

theorem part_llrlrrrrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrrll part_llrlrrrrlrlrrlr

theorem part_llrlrrrrlrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72e4b72d1e5c86d68eb504f25ce9c2766ad46cd5a838d66cc6ad369870762f87384db4d5ac396d416b2e6cc36c6d8381ab5359ac356a6ad9681b1e68cb6c635a6cd878f06da6d80f1a5d4c9b363596cc39356b4763b00d5ac6b3586ad4d66b0360d997e43d1e83d47a826e64dae4e85b65cd836c6d83b039c6ccb6e386e38436a6ad9687356ca0d8fc1cc5d3926b339b30e9c398d9a6cd878c1e4bd3c1395a36cb9b06d8e1cc6ad668e9c3a606ad4d969b2d0d5a9b2d365a06c0e95d3a26cad94d5b28d4d96cd26cb6461ad356ca6b546a6b64d6c8c0e790
  decide +kernel

theorem part_llrlrrrrlrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad962e715a9b8db0ad4359b2d1732d371b1688
  decide +kernel

theorem part_llrlrrrrlrlrrrrrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c36366c6cda18d9a6cd866cd8d9b0c366c6cd871b363666cc31ad6335a6cd860d5b34726cd8d6c391acd9a365b1b2d906ce398d9b1b3606cd8d9b0da6cc6b6366c0da9b36366c0d9b1b86cd8db00d6672b4d686cda70356cd1ce1ab66359ac31ab5a365b1b2d906cd366c3665b31b362d990dad36681b335b0e70d9b1b8d8723b27386cd8d6b0c366cc6cb9c1acd9c359ae0e61ab668d96c6ccb6406cb4d968d9b1726cd8b64365a6cb46cd8b64d9b16c81b366366c0
  decide +kernel

theorem part_llrlrrrrlrlrrrrrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d96c3669ae1c8d6c6cd8d96c0d66cd1b36366c1b669b36035b1a74d8c6cd396c3666d8721b363970d99b61c8d6c6cd8d96c03996a6e36339c46e3633671366c73619cd8dc21ad3996a3996a6e363371c40d9ad1ab539c5a86cda6b40eb1b3879391b6636c70ecdc1ce06cb668db1b836c7363706d8e0d9a6cd86ce34d6c6ce0db1c074e4b5b1b3879390d9b1b8e1dc70e46b6636c70d9b1b3706d8e01b2d371c5b2371b85ce26cd8e6c2db1b8435732d1ccb536c6e16ce206cd69ad0d9b40
  decide +kernel

theorem part_llrlrrrrlrlrrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrlrlrrrrrlll part_llrlrrrrlrlrrrrrllr

theorem part_llrlrrrrlrlrrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x74b9c3726b8d1d3669cb6039726c7398e9e340d5b2d1ccb4dc6c5cc86ad5a35a732d40e71ccb9cc7306cdce487356ad0db5035b1ada31b66c1b669b360f074ce718da6d8c366c6ae68c6d9cd01b2d371b16c8dc6c5ce26cd8e6c3366c435a732d4732d4dc6b866ce20792ec730e9b386cf0d1b58f3183978e1ad87398e639b386b8e40d5b2d1ce2d366c5a1ab568d5a6ce8b640366c6d86b64d6c86cd636c35b26b640
  decide +kernel

theorem part_llrlrrrrlrlrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrrrrrll part_llrlrrrrlrlrrrrrlr

theorem part_llrlrrrrlrlrrrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b366c3366c6cd84db16cd88d9b1ab61ad366c31ad98d66b60366c6cd866cd8d96cc31b358cd69b3611b34d9b0cd9b1b3618db19b36688366b4d86cd60d9b1b2d86cb6355b21b6359ab606b61b36366c366c6b360e9b35a0d99b306cb66c33566ad44d9b346cd366c2366738c366c6ccd86b2d98d56cc86b58d9b1b2d81ce339c606b636c0
  decide +kernel

theorem part_llrlrrrrlrlrrrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd86b366d035a6cd1b363666b0366c6c6e36360d99b1b363661b1b36366366b1b360e1b36366c3366c6ccd860d96c6cb646b36356b0e61b34d9b0d96cc6cb641b38e6366c6cd81b36366c366d1acda1b368d66b40d66cd1b336369b1b4c0db1b1b386d8d8d9b00d66732d4d5a1b35a6b40d99b361b6386b358d9ae0e46cd366c3596cc6cd2d9906d3366369b1b4c366c5ad3686d362da6c436a6cd8d99b301b36366c371c366c6d8dc1cc35b31b6386ad9c366b0e4369b46b4da1b362da6d06cd8e5b0d9c73360e9c1b34d99b30d996d31b362d9b101b2d39c5a36c6d85b26cd8e6c2d90d969ce2d1b6370b64db1b616c81b366366c0
  decide +kernel

theorem part_llrlrrrrlrlrrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrrrrrrll part_llrlrrrrlrlrrrrrrlr

theorem part_llrlrrrrlrlrrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7339b0e66e18e6cd366c0d6c6cd8d96c1d6b03a69d8c6cd8d6c61b34d9b0d99b61c8e9b34d9b00d969b8e2d91b8d8b99366c73616cd886b4e65a3996a6e362e7103c979c3986b98dc70ee1ce0d9a6cd872db0d06e9368f1ce1cc74dc70eb87206ad58d969ce2d0da9ad39c5a03a6cd366c1c76b426cd8d99b3618db39a0e9b34d9b0781b2d365a39c5a6cd8b4365a6cb4738b4d9b1681d4ce713a6b35a0d5b346cb6365b21db035b1a749b35e11d93936c6c63a9b34d96c80d66b1acd9686b358d69b2d00d9acd1b361ab64d6c86cd8d6c36c6d80
  decide +kernel

theorem part_llrlrrrrlrlrrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrrrrrrl part_llrlrrrrlrlrrrrrrr

theorem part_llrlrrrrlrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrrrrrl part_llrlrrrrlrlrrrrrr

theorem part_llrlrrrrlrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrrrrl part_llrlrrrrlrlrrrrr

theorem part_llrlrrrrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrrrl part_llrlrrrrlrlrrrr

theorem part_llrlrrrrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrrl part_llrlrrrrlrlrrr

theorem part_llrlrrrrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrl part_llrlrrrrlrlrr

theorem part_llrlrrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrrlrll part_llrlrrrrlrlr

theorem part_llrlrrrrlrr : start.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7d87bc505bbce0ba08
  decide +kernel

theorem part_llrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrl part_llrlrrrrlrr

theorem part_llrlrrrrl : start.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrll part_llrlrrrrlr

theorem part_llrlrrrrrl : start.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x77cb91e42fca11ba5f2e47c820dd65ac8f53a0aecae7194765cb49ac146d725765b23d90ead47a8320
  decide +kernel

theorem part_llrlrrrrrrlllll : start.l.l.r.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8e36c70d8db26cb59b3391e4d81b8de486cd6ac39b078e3c70399c69ad8d1b4cd9879b1b0dcc36d35ac35b06cce6d86d80eb47568766c6cdc1b8d836cd8db46b9836c6b4039c7c8de41d3b360db363603569b8e2e646ad4d9ce1cc5b398e621b5a3665cc839973c3c371c26b635a399a6b5a35cc6b90da6b41e4f0ed27406e7139ad38793906b54d59cd362d0da6ad00db6c70dc70f2721ad39e1d3b07346d8d836b698e369c036c71c9a6ad94d5aa3c7186cdcb90e6c35b26d0e6e51b8728e71b178cd6a7436c71ad93720dcb09b32de46c46b4da71a7363b0e70366ae5cc0f47841b5a9c728d95ac6ad94d6a39b1e1a03696ad561cb690
  decide +kernel

theorem part_llrlrrrrrrllllr : start.l.l.r.l.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad8d9b0e6c366c6c369ae7078d8736360da6cd91acdb3606cda366c1ad68da6ae50d9b606b8e9a6d343a71b393a73035b1b36836b46b395ca1b36c036c71ab535a1b636366e1b6039726cd8d86cd8d86e39c37583670db1ad1b0d9b86d81b371b0d66cd8dc0db335b0366b1b5b0366ae51ad3665ce3886d8e740d9d3686cd83c9e46cd8d9b0d69b6381ae6c6c359b36366d9839c6d806ce74366cdc6c06ae539b1c5cd8e23665ccc9b36c39b0d366d87361835ab51ad3996e320738d69ad4366e00d99a6b47366c398e6c6c3b1ad878e1ce381ae4d99ad4e06d399a738d8359a6cd8d8e6c366c6c0d6d26cb9b1c035ab45aad4e71c578e286d2dad10
  decide +kernel

theorem part_llrlrrrrrrllll : start.l.l.r.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrrrrlllll part_llrlrrrrrrllllr

theorem part_llrlrrrrrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1accd35a372da43a5b3718d5a6d380dc6d8396d1ae435a66cdb8ce4d60dc1b8e0
  decide +kernel

theorem part_llrlrrrrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrllll part_llrlrrrrrrlllr

theorem part_llrlrrrrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e4d8dd9b18e86c366c366d6a1b84f319e3236733986d86d38d9c36738760d69ad078da39c39b1b8373873835b1b3661b635b06d68d9ad0d9b41acce6d1b839b51b80762d9cb91b360db2d16b4d6cc6b436738e601b635ccd0d9b41b4da3572a6d33a64366e0c6e65ae70e708edb10dd1e0daba9d11da10
  decide +kernel

theorem part_llrlrrrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlll part_llrlrrrrrrllr

theorem part_llrlrrrrrrlrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d5aa35a9aad50
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b5a36b0
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce2b9b458e9ad1b35a85a6b4d68d69ab50b4355e38a9cb68db0b4d96ad61b2d6a1720
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35cc742e72f246e61cd7328dd3073636c13969ab3634d9b35873607723c3a67381ba373838dba18d9c67389ad3633a711b36363636c6c6366c6cd86ce366c1ce1ad366c366cd83606b4d68d666d8d8d86cb6c6c606ce59b4366c0f4bcc479748765764e8a3ae7123b1e00
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cec38db18dad1d683a5d31d365a3a6cb5036cdb838db187b199b9c3b0e036669ec707633b18dad91cd681d99c8db3730e36c60365acd686b5ac1b1b63b09b2d6a6b4356b4da0d8d6b51ad8466ad355a8d69b2d94366b46cd68371b60b56a6ad46b535ac14d95a6ab54732d66b4366d17286ad4d5a8d5b3626ab9941b4da19ab53566ad0d5a9ab3568321ad8d8cec7135b31ad19ad8da234d9ac6cd87366c1b63c1b4d6c36cd831ad4d68d69ab543665b4d68366c35a9acd5a1ab66b4186c0dd3a2f11bcc5ce21ae785793b2298d78ed0aed276914c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ba373838dba18db1b19cc9b366c370d8ed1c46c6cd8e6c3635b1b44d9b1b361cd9b06d3686b6366c36cd830d61ab371c67388d8d669cd8e6c36706cb6c6d861ad03cbcc479721d5b8a4eb64a0
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrllllrrrll part_llrlrrrrrrlrlllrllllrrrlr

theorem part_llrlrrrrrrlrlllrllllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cdcc637239b9931b50d6cc6b660b969b38e638ec61b93cc5ae36381ab539b1b6169b6368cd0da9e32b671681b359ad0d9ac1b30
  decide +kernel

theorem part_llrlrrrrrrlrlllrllllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrllllrrrl part_llrlrrrrrrlrlllrllllrrrr

theorem part_llrlrrrrrrlrlllrllllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrllllrrl part_llrlrrrrrrlrlllrllllrrr

theorem part_llrlrrrrrrlrlllrllllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrllllrl part_llrlrrrrrrlrlllrllllrr

theorem part_llrlrrrrrrlrlllrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrlllll part_llrlrrrrrrlrlllrllllr

theorem part_llrlrrrrrrlrlllrlllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a3b1c572a74cad43666ad4d6a0
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35ad0d9b43366d1cd84d66b1ab4d5a1b58d69ab419b356b0d9ad423569aad46ce2b994d9b15d8e286cd5a356a732b6507386cd6355a9ccad436c6b356a09b2b53656a366c6d856d8f0a6cd8adb1d850d5a9aad478e2b994d9c5738a0e70d59ab1ccad4e715a86b358d56a6ab5060d6c6d16e3a26cb6b4396c8ce5b46b6446d366ad4366d834d9ad61cd84d69ab46cad4e656a86b5a35a6ad41b1acd68d5a6ad0da9ad35a0c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b5366c6d8359ac73636c0e5c9b38e6c35b06cd69d2e50d9b06f238d9c35ac6b9937321b4d68366cd68736036e3966ce359c0d9bc81b569b1b363706ce3b01ccd69359b19b3366398c3c9ce46d368d6d0d66b1c83a6d1b1ce37303ad19d26ad9b18d5b388d69a6b4c35a9b51b06d368d6a6d1d8e326b4da35aa6b503674b53a5d3800
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4da36c70d9b1b360d9b1cd839369ad1b35a1b368d9b06cd8d9b072369d1b4da1b361c9ad368da9b0d69b46b4da0d9b1b60c39ce1d876386b36c36cd81b366c367306d8ec1b3668d999b35b1b60366c6ccd98366cd61b35b036c706d63366cb436c66d98c3670d9a6d86cd9ac3b06b4db2366cd86d81b35b0d9b41d8e035a6cd8d9b0dcd81b3671b386ce36701ad9368dc9b435a9ad1ad93681b31b63398da6c36c70d9b1b1b36386cd8d9a1d3836c746d8ec1b6361ce1b4da366cd86d8366d1b36c0d9b46cd83a700
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce2da6d0d65b388e669b39873636c1c8d9c6cd86ce2d9c4d95b3620da7474c6d3a3a706d362d6a6b4399b16d3621b398d69b46b4e86b4da35a6d00d66b1c9b33663670c6cb6365b23666cd1b63861b4da369d0d96cd8399c6ce1d3839c6ce1b362d69b43596cd880
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrlllrrrrlll part_llrlrrrrrrlrlllrlllrrrrllr

theorem part_llrlrrrrrrlrlllrlllrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce4da72366cc7386ce398e66c390ed8e1cdb1e06b4d68d9ad0d96cd835a6d346d8e80e9b91b8793c8ece1cec700eb46726ce34b6664d9b386e61ce19b368e6c348d969ac76386ad363b1c1b63636cd8366c70da6c39c366c6cd86b6366c1b34d874e035b38c6b9986c6cdc8d69b1c9ad8d8e63900
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrlllrrrrll part_llrlrrrrrrlrlllrlllrrrrlr

theorem part_llrlrrrrrrlrlllrlllrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72e4da6d1ad1b360d9d2d4da9d1b4e21b36d037471b386b95a356a6d8d8d36c7860da6e64da8366e1b60366c69736370d26b632d9a736191ab9a39c3366c6cd878e18d9ad866b4d9a39886d9c3b360d9cce436359a5cd8d8e49ad8d8cd9a6cd873106cd8db1c36cd8d9b036ce63670756b40d9c66b635b1b06d9c6c3b34d9c0395a738b646cd8d8cdb1c4db1b4673636c306cd5a3996a6cd8cf1c40d9b4e8d4e9c73886cda6d00
  decide +kernel

theorem part_llrlrrrrrrlrlllrlllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrlllrrrrl part_llrlrrrrrrlrlllrlllrrrrr

theorem part_llrlrrrrrrlrlllrlllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrlllrrrl part_llrlrrrrrrlrlllrlllrrrr

theorem part_llrlrrrrrrlrlllrlllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrlllrrl part_llrlrrrrrrlrlllrlllrrr

theorem part_llrlrrrrrrlrlllrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrlllrl part_llrlrrrrrrlrlllrlllrr

theorem part_llrlrrrrrrlrlllrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrllll part_llrlrrrrrrlrlllrlllr

theorem part_llrlrrrrrrlrlllrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f8e0df1836a6cdc36c1b335a71b63c03d8d9b0e6c1ec6cd878e06e72e91b38cdb1b1acd81b3672e6036ad4d8e71b93720d6c7600f31c6db1c374e07b30f660ecdb0db07b3636c00e65a736370b71c46cda398cdb1c4db1acd56a1b36c1a6cd9ab4366d086b3996a3996a736370b9b1e10366b1cad3995a1b366b03a96b4f27426f8e0f31c35a6b2d366b61cd81dc8f0d981ba4ec5d6e1b60f8cc06d4d56e3c2c369ae6581b64da0
  decide +kernel

theorem part_llrlrrrrrrlrlllrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrlll part_llrlrrrrrrlrlllrllr

theorem part_llrlrrrrrrlrlllrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b664f25ad371c36748371b724366b568736839c738399cc7316cd8e6d1b836c70e5c9c86b398d9b3873439b1b60db1c6d8e1b63c0e71c9ae3a61b6359cb50d9ad606cda72d0e6c1b367c0e6b8369ace65a1cd6b0366c6d806cb99cc6c35ac36731ce1b391ace636738730db1e0db4786da3c1b63806ab995a8d71c5cc9cb68d6c2db1e10dab1ab4f1c56a81d996cc8f6643ad47a80d6c9b469b3636c39c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrrrrrrlrlllrll part_llrlrrrrrrlrlllrlr

theorem part_llrlrrrrrrlrlllrrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad4dc59cf0b0d95b8a6d68e9ad42d36b46b4d5a85a0
  decide +kernel
