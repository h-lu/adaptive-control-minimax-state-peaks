module

public import PeakReview.Proofs.MixM1.Part0055

/-! Mixed root 1, leaves 1099746 through 1118349 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrrrlrrrr : start.r.l.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b366c366d360b59ad361ad9b04d6c6d85ad9a36b42369b1ad35a1b4da35a6b416b64d68d96d8db09ae710d6a6b46cb5b1ad84d74e8826ccda6c366c6d3682d69b46b64d686b4d8d6c9ad0435b346d685ad9a3ac26d63a2ec7446b4da35a6b435a6c6b935a0b5a6b4738b6cc7584d974e886b4d8e9c5d389ae504d9b1ad3686cd35a6d05b3635ca6b435a6b4d6820
  decide +kernel

theorem part_rlrrllrrrlrrr : start.r.l.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.r.r (by decide +kernel) part_rlrrllrrrlrrrl part_rlrrllrrrlrrrr

theorem part_rlrrllrrrlrr : start.r.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_rlrrllrrrlrrl part_rlrrllrrrlrrr

theorem part_rlrrllrrrlr : start.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_rlrrllrrrlrl part_rlrrllrrrlrr

theorem part_rlrrllrrrl : start.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_rlrrllrrrll part_rlrrllrrrlr

theorem part_rlrrllrrrrll : start.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x738b6c6d84d97388e67335b0e6c1ce366ce1ad9c04d96e389b2e711b363719b637023666cda1b38d9b05b4d68d9ad0d9b46cd826cd9c366ce0b69b1ad35a1b4da35a6b411b36366c366c6c366c6cd86cd8d8366c6cd86cd8d9b06d35a366d0d9ad1b36026ce366c36c6c2d9b1b361b36361366cd86cd9c16d368da6b4366c6cda08d9b1b26d8d8db1b06cd8d9366c6c6cd8d810d96c9ad1b36c6d8374e826cb64d6c8d9b636c1ba7411b636c2d99b4d86ccda6d04e9d16cd98d9b308d9b361b366c1b4da369ad0da6d1b4d681ad8d730d9b1b4da1b3635a6d0135b1ad85b3635a6d0d9a6b4da09d3a2d9b361ada6c11ccd9b0e66cd8369b46d35a1b368d9b40d9b31b36706d3635a6d0da6d1ad35a020
  decide +kernel

theorem part_rlrrllrrrrlr : start.r.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad935a35b26b6435a9ad1ad935b20e71758e89b2e991ad8d730b66c6b4da1b34da6d04e9d16cd9b0d9b4d821b2e64d5a8d731b985acd9b435b3609b4ec2d6cd875840d69ad1ad35a1ad35a35a6b41ab535a39c5ad8db09b2da74435a6b4738bac744d974c80
  decide +kernel

theorem part_rlrrllrrrrl : start.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_rlrrllrrrrll part_rlrrllrrrrlr

theorem part_rlrrllrrrrrl : start.r.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e9d0db0b69b61acd9b0d99b3606cd9b361b366c04e9c5b63b09b2e711d8ec3666cd873366c0e71b366c366cd808d9b361b366c1b4d8d69b4369b1ad35a06d8d6c3666d361b3369b405b36366c366c6cd8369b46d3686d368d9b40d9b361b366c1b4da369b4369b46d36809b366c399b360b69b46b4d686b4da35a6b4135cc6b6616cd8da6d0d9b1ad3682366c6cd86cd8d9b06d368d9b4366d1b3606ccd9b0d99b360da6d1b4da1b4d68da6d010db1b16db1b60f4e826d8d8b66d8db07a7411ce8d6cc6cd98366d8db02d6c6b61b36369b4366c6d3681d8ec366cd86cd9b013a746cd9b0d9b360738d6c6b605ad98d6cc369b1b4da1b4d8da6d036c6d86ccda6c3666d36020
  decide +kernel

theorem part_rlrrllrrrrrr : start.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d6c9ad0d69ad1ad935b20d96d8d6c272e7446d36c2d9b361b366c139c5ad8d6c21ce2d6c6d84d96d3a236c6b616ccda6c3666d368274e8b66cc6cd9840d69ad1ad35a1ad35a35a6b41ad935c8d974da26b9c435ce26b51b2db1ad84e5ce880
  decide +kernel

theorem part_rlrrllrrrrr : start.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_rlrrllrrrrrl part_rlrrllrrrrrr

theorem part_rlrrllrrrr : start.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_rlrrllrrrrl part_rlrrllrrrrr

theorem part_rlrrllrrr : start.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r (by decide +kernel) part_rlrrllrrrl part_rlrrllrrrr

theorem part_rlrrllrr : start.r.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r (by decide +kernel) part_rlrrllrrl part_rlrrllrrr

theorem part_rlrrllr : start.r.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r (by decide +kernel) part_rlrrllrl part_rlrrllrr

theorem part_rlrrll : start.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l (by decide +kernel) part_rlrrlll part_rlrrllr

theorem part_rlrrlr : start.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b34d9d38e70e9c7381ae71ce1ce39c079c731ce39c0f38d8e71b01ba7473874e8e9c0dce39c39c7380f38e70e71cc1e71b1ce3600e71cc6b9c738738e7036738e70e71ce03ce36399b06d9b1b3603738e70e71ce06ce71ce1ce39c0799b1ccd836cd8d9b00367666cc3b33660e9d0eccd987666cc1ce06cd8eb3661e66cc1d8ec1d99b0eccd83a7600d69ce9d1d386d3a3a740e74e39c3a71ce03ce398e71cc1e71b1ce36035d3a39d0e71ce06b9c738738e701e71d1d8e0f38d8e71cc01b398e738e70e71ce06ce71ce1ce39c0799b1ce360ecd8d9b01ae71ce1ce39c0d9ce39c39c7380f38d8e71b06e71b1b36006bb334766c1c759ad0c367668ecd839d83ad1d6878ec00
  decide +kernel

theorem part_rlrrl : start.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l (by decide +kernel) part_rlrrll part_rlrrlr

theorem part_rlrrrll : start.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1b1b360d69ad46cd6a1b35a366c1ab5356a36732e990d9ad1b360366c6c6cd86cd8d8d9b0366c6c6cd8d86cd8d8d9a6c1b2b650d9b1b1b361b34d8d686b4d5a3674cb94366b1b360d6a6cd5a86b6681b3636366c366c6c6cd81b34d8d68da63656ca0d5a95ab528
  decide +kernel

theorem part_rlrrrlrl : start.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3363356cd8c5b339366c6cd86cd8d826ecd846d66cd8d9137487666cd838e93669b361b1b1b2395b28c8dd499b1c3666c6ccd86ac366cd8d8d9b0d9b1b1b360d996ccc3a4b66c6c6cd86cce4d99b30765c8ead41b2b65247531b3363666c360
  decide +kernel

theorem part_rlrrrlrrlll : start.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce2b5b14d9a6cd86b616b4d9b0d6c2366cd8ad9b190d9cad46cd835b1974a6b66c368b6b47446cd9b1a5b363521b356366c0d66cd86b6685ad9b0dad09b668eb0b6b47446cd8d9b0d9b1b0b66c6cd86cd8d84d69ad1b35a86cd8d9b05b35a366ad43669b36086d68cba64e9c5cc8d9b196cd8c9b34d9b0d9b0b5a6cd86b6106d68ec2ea713b1c5cc8d9b1b361b363616cd8d9b0d69b09b36366ad435a6cd82d69b356a1acd9b043996a6a9ad8cb5a64d66cd86b616d9a3a20366c66cd86cd8cd9b06cd8cb66c724d9b1b361b363616cd8d9b0d9b1b08d9b19b363644d9b36392d9b1b246366c6c96cd8d926cd8d9b0d9b1b0b66c6cd86cd8d846cd8d93666c89b366c6c96cd8d48c0
  decide +kernel

theorem part_rlrrrlrrllrllll : start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6c2d9b1b361b36361356ca9b3636c366c2d9b1b361b3611b36715b36321b3556ce28d9b05ab654d9b1b1b3616cd8d8d9b08d9b38ad9b190d9cab6546cd82366c6c9b36366c1b3364d99b304
  decide +kernel

theorem part_rlrrrlrrllrlllrl : start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b0d9b19b3630da9b363670b6c6c6cd846b6526cd5a8d9b06d4d9b1b385ccd8d9b08d6ca4d9b5182
  decide +kernel

theorem part_rlrrrlrrllrlllrr : start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d4db1b1b385b3636366c2366ad950d9ab51b360b6a6cd8d9c2d9b1b3611b356ca86cd5a8d9b04d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b51b36a1b368d9b046cd8d8d9b0b66c6c6cd84d9b1b361b36366c16cd8d9b0d9b1b36086cd8d8d9b0b66c6c6cd84d9b1b361b36366c16cd8d9b0d9b1b3608e55b2a6cd8db0d9b0b66c6cd86cd8416cd8d9b0d9b1b360b66c6cd86cd8d9b04d9abb191b361b36366c16cd5b3628d9b0d9b1b3608db1b1b3616cd8d8d9b09b36366c366c6cd82d9b1b361b36366c10d9b1b385b636366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046ad95366c6c6cd85b3636366c208
  decide +kernel

theorem part_rlrrrlrrllrlllr : start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_rlrrrlrrllrlllrl part_rlrrrlrrllrlllrr

theorem part_rlrrrlrrllrlll : start.r.l.r.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_rlrrrlrrllrllll part_rlrrrlrrllrlllr

theorem part_rlrrrlrrllrllr : start.r.l.r.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b5356cc8d9ab54366b51b360b6a6d3636c2d9b1b1b3611b356ca86cd5a8d9b04d74e89ad91b2d6d1b1365b636c21ae64d6e235ca6cb5b47105b366366d82d9b1b361b36366c136c6d85b38d9b0d9b1b3608db1b61b3616cd8d9b0d9b09b3366c3666cd82d9b1b361b36366c10db1b16cd8db0d9b09ad8d730b66c6cd86cd8d9b0472ad9536c6b61b3616cd8d9b0d9b082366c6d86cd86cd8d9b0d9b06d4d9736c3708d9ab6714366b51b360da9b636369b0b66c6c6cd846cd5b2a1b356a366c04d9b1b361b363616cd8d9b0d9b1b09ad4d732366b990d9ad46cd82d5b2a6da362d9b1b361b3611b39c56cd8c86cd5ae28d9b046cd8d9366c6cd8366c6c9b36366c08
  decide +kernel

theorem part_rlrrrlrrllrll : start.r.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_rlrrrlrrllrlll part_rlrrrlrrllrllr

theorem part_rlrrrlrrllrlr : start.r.l.r.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b2ad9c5366c6cd86d8d85b36366c366c6c23656cd89366ce2b66c518d9b15b36326cd8d9b0d9b1b0b66c6cd86cd8d846cd8cd99b226cd9b1c96cd8d9230
  decide +kernel

theorem part_rlrrrlrrllrl : start.r.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_rlrrrlrrllrll part_rlrrrlrrllrlr

theorem part_rlrrrlrrllrrlll : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d5ca6b435b360b5ab94d61b5a135acd86d685b5a3a88d5a9d8cb6d1c46cd9c56cd8c86cd68d9b05ab536c65b68c8d9b38ad9b14366b1b3609d38bb1d1395cc8d9a6cd86b616cd8d9b0d9b09acd9b0d6cd82d69b361ad9b04356a6b472bb1936cd1c5ad9b0e882eb1d1758e89ccb991b36366c35b0b66c6cd86cd84d69b361b366c16b4d9b0d66cd821ab5358e574c9ad9b0e8b5b3474410
  decide +kernel

theorem part_rlrrrlrrllrrllrll : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b366c35b360b59b361ad9b04db31d616b66c36b42366c6cd86cd8d9b05b4da8d9ae50d9b1b3609b36366c366c6cd82da6c6bcc7135d3b086cd8da9ba6410dad1d616b668eb09d38bac7446cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361ad366c16cd8d9b43669b36082d69b361b366c16b4d9b0d66cd826b66c36cd0b56cd86b66846cdca366d4366c6cd82d9aba51b36a1b36366c1374c9b51e32e6c7613c716b66c36cd086cd8d6a6aec64174cbac64e5728e6c65b3636c26cd9b0dad82d69b361acd9b04366c6d4e996d8c821ad9a36b42d6cd86d684eb1d175a3a2366c6cd86cd8d9b05b36366c366c6cd826cd8d9b43669b360b66c6cd86cd366c104
  decide +kernel

theorem part_rlrrrlrrllrrllrlr : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13669b361acd9b05b36366c3669b3608d9b1b1b3616cd8db0d9b09b36366c366c6cd82d9b1b361b36366c10d9b1d16b4d8db09ad9b0d6cd0b59b361ad9b0472ad95366c6d86cd85b36366c366c20b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9a6cd82d9b1b361b34d9b046cd8d8d9b0b66c6c6cd84d9b1b361b36366c16cd8d9b0d9b1b36086d363b0b5a6c6d84d66cd86b66c16b4d9b0d6cd82356ca9b3636366c2d9b1b61b36104
  decide +kernel

theorem part_rlrrrlrrllrrllrl : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_rlrrrlrrllrrllrll part_rlrrrlrrllrrllrlr

theorem part_rlrrrlrrllrrllrr : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad358db347585ad9a36b4274e8bac7443669d38bb1d1395cc82d669ad9b0dad0b5b346d684eb1d175a3a21ad3b1d1753a2732e6413669ccba64d6a1acd69ad05ad3a7174e26ad435acd08
  decide +kernel

theorem part_rlrrrlrrllrrllr : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_rlrrrlrrllrrllrl part_rlrrrlrrllrrllrr

theorem part_rlrrrlrrllrrll : start.r.l.r.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_rlrrrlrrllrrlll part_rlrrrlrrllrrllr

theorem part_rlrrrlrrllrrlrl : start.r.l.r.r.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69ad0d69ad35a0b669ad4d686b359ad04d66b4d686b59b05acd69b0d6cd08d6a6b646cd6c86cd68d9b05ab53997632366cad9b190d9ad1b3609ad35a35cc9ad90d69ad1ad935b20b9974e26b51ada362d9a6cd86b613a6d85acd9b0d6cd821ad4d68e574c9d8e2db3474410
  decide +kernel

theorem part_rlrrrlrrllrrlrr : start.r.l.r.r.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad368d69ad0d69b1ae4d682d69ad1b8b731d61365d3886b4d8e9974e26b504d9b1b4da1b34d69b416cd8d729ad0d69ad35a08d6c9ad1ab9935ce21ad935b235a9ae6416d8dc2d99b361b638d9b04e716cd9c366cd82369b61b616cd8d9b0d9b09ad98d6cc2d9b1b361b36366c10d996d36c3b09d3a2d6cd86d9a11aad9539b46c5b36366c366c209ad35a35b26b435a6b46b64d682d96d8db09ae74474da2d99b361b3366c13716b66366cc21b2ec744e5d388db1ad85b36366c366c6cd8274e8b66cd86cd9b0410
  decide +kernel

theorem part_rlrrrlrrllrrlr : start.r.l.r.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_rlrrrlrrllrrlrl part_rlrrrlrrllrrlrr

theorem part_rlrrrlrrllrrl : start.r.l.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrrrlrrllrrll part_rlrrrlrrllrrlr

theorem part_rlrrrlrrllrrrl : start.r.l.r.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b539974c8d9ab550d9ac6cd82d9d32e991b356a86cd8d9b04e9974e26ae51b4d8db0b5b1b61b61359b361ad9b05acd9b0d6cd821ad4d68d5a9b632db47105d38ba71395ca35a6c6d85b34d8d6c26b366c35b360b5a6cd86b66c10d59a6ad4db196da3208d9b1b361b363616cd8d9b0d9b1b09b5366c6c6ce16cd8d8d9b08d9ab654366ad46cd82da9b363670b6c6c6cd846cd5b2a1b356a366c10d9b1b361b363616cd8d9b0d66c26cd8d9ad435a6cd82d69b3586b66c11b3632d9b1c9366c6cd86cd8d85b36366c366c6c20
  decide +kernel

theorem part_rlrrrlrrllrrrr : start.r.l.r.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d6a366b50d9ad1b360b6a72ba646cd5aa86cd68d9b04d69ad1ad935b21ad35a35a9ad905ccba7135a8dc716b4d9b0db09d368b5b361ad9a10d69ad1ab53996d8c82366c6cd86d8d85b36366c366c6c26d4d6c8d9ad4366b51b360b6a6e38b5b1b1b3611b356ca86cd5a8d9b04366c6cd86cd8d85b36366c366c6c26cd68d9ad0d9b1b360b66b1b35a1b34d9b046cab66c5366c6cd86cd8d85b36366c366c6c20
  decide +kernel

theorem part_rlrrrlrrllrrr : start.r.l.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_rlrrrlrrllrrrl part_rlrrrlrrllrrrr

theorem part_rlrrrlrrllrr : start.r.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_rlrrrlrrllrrl part_rlrrrlrrllrrr

theorem part_rlrrrlrrllr : start.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_rlrrrlrrllrl part_rlrrrlrrllrr

theorem part_rlrrrlrrll : start.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_rlrrrlrrlll part_rlrrrlrrllr

theorem part_rlrrrlrrlrl : start.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad4d5cc8d9ab50d9ad46cd83956ca9ccd6c36c2d9b1b361b3611b3655b2a1b35728d9b035ce26b646cb71c4d974e886b9935b235a9ab9906b98dcc2d66cd86b66c136c7616b66c3ac23671b361b63616cd8d9b0d9b1b09b366c366cd82da6d1b35a1b36366c10ed196d9a3274e2e9c4738ad9b14e66b61ad85b36366c366c20366c66cd86cd8cd9b06cb54e9c5ada36235ca4d9b2d463655b38a6cd8d9b0d6c6c2d9b1b361b363611b2b66c49b366c56cd8c8c0
  decide +kernel

theorem part_rlrrrlrrlrrl : start.r.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72ae54e66cd873616d8d8d9b08d5b29366cad518d956ca9b3636c366c2d9b1b361b3611b2b6526cd956ca8c367386b9c16cd9b0d9b3609b636c2d6c6b611b3b0dc366c6cd86cd835cc6b9c1b36366c366c6cd809ae6362e66b61b84db1d85ad98d7308d7471b36364d9b1b36046cd8d9b0d9b1b360b69ad1b3686cda366c13666cd86cd8d9b05ad368da6b435a6b46d35a08d9b1b1b361b3636366c1b36366c366c6cd8366d1b361b368d9b01366c6cd86d8d85b36366c366c6c26cd8d9b0d9b1b360b5a6b46cd686cda366c11b36364d9b1b360d9b1b26cd8d9b020
  decide +kernel

theorem part_rlrrrlrrlrrrl : start.r.l.r.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad935b2365b636c26cb9c435b26b646cb6c6d84d974e20d6c6b616ccda6c3666d368274e8b66cc6cd9846cda6c3666cd82da6d1ad35a1ad368d69ad04d6cc6b6616cd8da6d0d9b1ad36821ae635cc2d9b1ad3686cd369b413a745b366c35b4d823671b361b38d9b05b4d68d9ad0d9b46cd826cd9b0d9b382da6c6b4d686d368d69ad040
  decide +kernel

theorem part_rlrrrlrrlrrrr : start.r.l.r.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2db1b61365d3a23665b4d8dc274e2d9b31ad9c10d96b326cba7446ad5365b368d883719b361b638d9b05b4d68d9ad0d9b46cd826cd9b0d9b360b69b1ad35a1b4da369ad046cd8db0d9b0b66c6cd86cd84d9b1b361b36366c16d35a366b4366d1b36086d8e366c36c6c2d9b1b361b3636361366cd86cd9b05b4da366d0d9b1b3608d956ca9b36366c35b1b0b66c6cd86cd8d840
  decide +kernel

theorem part_rlrrrlrrlrrr : start.r.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_rlrrrlrrlrrrl part_rlrrrlrrlrrrr

theorem part_rlrrrlrrlrr : start.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_rlrrrlrrlrrl part_rlrrrlrrlrrr

theorem part_rlrrrlrrlr : start.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_rlrrrlrrlrl part_rlrrrlrrlrr

theorem part_rlrrrlrrl : start.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.r.l.r.r.l (by decide +kernel) part_rlrrrlrrll part_rlrrrlrrlr

theorem part_rlrrrlrrr : start.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1b1b360da9b2e6c6c46cd5aa1b356a366c1b4ab654d6c6d86cd86d8d85b36366c366c2366cab654366d2ad951b360366c66cd86cd8cd9b0366c6c6cd86cd8d8d9b06cad94366c6c6cd86cd8d8d9b06cab654d9b1b361b63616cd8d9b0d9b1b08d9b2ad950d9b2ad951b360d956ce29b36366c366c6c2d9b1b361b363611b36715b36321b366c56cd8c8d9b01b363366c366c66cd81b3636366c366c6c6cd83656ca0
  decide +kernel

theorem part_rlrrrlrr : start.r.l.r.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.r.l.r.r (by decide +kernel) part_rlrrrlrrl part_rlrrrlrrr

theorem part_rlrrrlr : start.r.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.r.l.r (by decide +kernel) part_rlrrrlrl part_rlrrrlrr

theorem part_rlrrrl : start.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.r.l (by decide +kernel) part_rlrrrll part_rlrrrlr

theorem part_rlrrrr : start.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab59b363636706cda6d91b3a86cda36701e71c7381ad9b1b1b383ca0d69b36a6d1e993b21b4da3b27640d9d3a3b2743a74764e80f64ec8e70e751ce079c73874e39c0366d368e750d9b47381b3a74764e86d3a3a74079c71ce0f4e39c39c73800de66723b33660ea3ccce460d66b66c71b38366d368e74366d1ce03ce3b0ec60d5b3636c36c707941ea50
  decide +kernel

theorem part_rlrrr : start.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.r (by decide +kernel) part_rlrrrl part_rlrrrr

theorem part_rlrr : start.r.l.r.r.ok :=
  Work.join start.r.l.r.r (by decide +kernel) part_rlrrl part_rlrrr

theorem part_rlr : start.r.l.r.ok :=
  Work.join start.r.l.r (by decide +kernel) part_rlrl part_rlrr

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rr : start.r.r.ok := by
  apply Work.checked _ 0x1ae5a3999ba374371b037168dd1998
  decide +kernel

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 1) 120 (mixRoot 1) = true :=
  from_source 1 part_top (by decide)
