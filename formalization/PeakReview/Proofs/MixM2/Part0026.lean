module

public import PeakReview.Proofs.MixM2.Part0025

/-! Mixed root 2, leaves 458024 through 475742 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrllrllr : start.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b35b26b64374e835b26b64738d9b0e66b4274e8d731b39c10d9b4d89b9c4738b5b361b704e66b98d6c20d5a9ab51b2b53656a1ad35a2d6c9ad910da6b98733698d9c6d3681b8e6b41ccda63671ad36835a9b2d690da6b61ad9365a06b9c35cc369c726b90e9d1cce64e67388369b46cd89ce2d6c474ec366c6cd82733698e67388d99a6d35a106d8ad3b15a36c569d8ad0e7172738b916e366c2e4d66cd85c8837389d1d38b5b1b3984d5cda21ae713a365ad3626ba7441ad35a35a6b0d9b16d368878dc4ce6d16cd89cf10e745acd89bc46b98d9ce0bd1c4e6d16d3588359a9ab51acd62e59ac40
  decide +kernel

theorem part_llrllrllrll : start.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllrllrlll part_llrllrllrllr

theorem part_llrllrllrlrll : start.l.l.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x768b6b134ba6b6173626b44d6c73359b05acda2768bb445b3366366b1cad4d682d6a6ad699139ad61735a22397899b68b94c6d358bc535c8d6a6b5174d6c29e8bb104
  decide +kernel

theorem part_llrllrllrlrlrl : start.l.l.r.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b364d96cc8e9b453a6b51b3688d5bc326add1ce27845af469c399d3a394e68389ab5365b323a6b9850d99a9ab6616d8d74c3709ab64d96cc8e74646ba7987389b9d40f19d993ac8dd1c4e74738836b1b56a0b99d3a37453751a1b4e3d1b85d3cc3709d4e8f141b636ad04d99e326af47389c616b698d9ce2d4f20e20d6b30
  decide +kernel

theorem part_llrllrllrlrlrr : start.l.l.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2d993665b3623669ad44d6a6ad91b4d6c2366c78bc4d86cd8ea7645d3b0a7a2e505ab9e264d974ec2e7139c889ad98d99ad360b5b31b33644366c6cd86cd8d69b05ab64d5ccc26cd98d99b360b66cc6ce3511ad363cc9d9c4766389ba8e9d846b0e7271b1d9b0ecd82e9b584ea76647663b3608dc59e2c0b99d93b388e713751d38873938ecd87585ce8e2798ece0b9c41b6366ad41366c7a2bc535a1b363a76615d3b30a7a2bd1416ae5e264d974ec2e7139c8c20d6ad4d60
  decide +kernel

theorem part_llrllrllrlrlr : start.l.l.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrllrllrlrlrl part_llrllrllrlrlrr

theorem part_llrllrllrlrl : start.l.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrllrlrll part_llrllrllrlrlr

theorem part_llrllrllrlrr : start.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce8da6b50dc35a9ab646b4d9b309b68e6b40da9d46b98d9ce09b369ad41b2d99365ce236669ad44d6a6ad91ad366cc20d5a69ad358d5a83c735a1c6d35b0d69ad0e6da06d35cc35a6b439cda0d9b2732d991e8c9cd6a366c41acd359a9ab50369972e4c9adc4ccda6d85b4d6c272e461ae98dc99b8b9b13830
  decide +kernel

theorem part_llrllrllrlr : start.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrllrlrl part_llrllrllrlrr

theorem part_llrllrllrl : start.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllrllrll part_llrllrllrlr

theorem part_llrllrllrrl : start.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad68cec5399d93a1d339741b2d93972366c5ce20e5b269b29cd353969cc8d9b3616cd8835b6327991acd4d5a9ad0cb59ab354646a9d2e9356a351e62d3a64d9aad4656b5a328d50
  decide +kernel

theorem part_llrllrllrrrl : start.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7b1933d324d69b2b5195acd58ca359399b361b39c16d8d8d9ad09ad8db0b5ac7336c119b3639d1ba25cad43a5b1ccec760ad9ba142d69e8b744b5a46ccbb1db05d8e26e8b74444d99b358738d95a85b335a35b1ad2d6089b632d672d1b366c13a65b3670d9ac2356a3969d8cae6519ad2d93b1d85d8e89d3b0ba7611b0ec9d1b1b536a2ec76135a05ccd95a8cd69b8b744b5a474b4ec7615ce2826b40ea9d46cd32b651a9b4ec2e6b44bc56a35a7335a16b4d9ac25d62bc50d5b3635ac25b69d829b35a3359ab1ab53656a0ad666b4da6b4140
  decide +kernel

theorem part_llrllrllrrrr : start.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd636a6d0d66b46ad0dd389d91b1d38b6731b39c1366d36c23586d93a366356b636c26ba711b4e80da7474e86d3a35a1b5358d56e8a6ad435a9ad1aba714d6a80
  decide +kernel

theorem part_llrllrllrrr : start.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrllrllrrrl part_llrllrllrrrr

theorem part_llrllrllrr : start.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrllrllrrl part_llrllrllrrr

theorem part_llrllrllr : start.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrllrllrl part_llrllrllrr

theorem part_llrllrll : start.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllrlll part_llrllrllr

theorem part_llrllrlrl : start.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d666b4c399cc6ccd69838d69d3361d33698d699ad306f035a6b46b4d687aad50e398bd5a87b06c46b4d8d69ad0d9b16cd886b4ec656ca35a6ad41ad335a63d1c6c5cd88d69b46b4e86cd8b66c4359aad46b4d5a80d99b31b33661b361bd06ccd98d6746b35a0d9b0eb47581b36359b0d996cd88db56a0d69b51b360d66b46b35a1b362d6c4735c8d6ad506b4d5ca366ad00
  decide +kernel

theorem part_llrllrlrrl : start.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce8d669acd46b4d68d69ad03a6b986b4d5a366c6b4d603674e86d6b35035bc31ccdd4ea1e06b35356a35a6b46b4d681af18e678e9ad8383669ad1ad35a35a6b01ab535a74cd0e9ad1d580e71ad35a35a6b4366c5b39886bb18d9b9c3835a6b1ad35a1b362d9b106e35a6b46b4d61b362d9b10e746b34d69a8d9a5b36206cec70e66e63835a6b46b4d6873398b66c435ce9b60e1ccd9b98dcc1ba7406b4d68e569cad0d66c66cb935a20d74c6ba61ad358d69ac366c5b3621af18e66e744e835a6b46b4d61b362d9b100
  decide +kernel

theorem part_llrllrlrrr : start.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b358d9ac35d1ad1ae8d683b1b61e5a72d0dad3580d69ac6b4d686b4d68d69ad06cd8d9ac359ad1acd680d9ac6cd61acd68d66b41ad8e66c35ad361ccd9a06b4da35a7435a6b46b4d68366b1b3586b35a359ad00e5e472e472ec8f1721e38ed8782f1e1d9ad0eda046e35a6b46b4d687339c2e678e1072e4d68e5c9cb43b35c876d0766cb5b10f5c8179a6d2db10eb5c83acd9a5ad21ead408d746b46ba35a1e38f862f68787a3841e2f2397239746b43b1d8799ad0eb5c81771ba08d6c6ce61ad35a35a6b439c78e173398839726b46b4d6875acb0eb65a83d51eb40bb1d846b8d68d66b43d687a1e8e16ceb1d1d3080
  decide +kernel

theorem part_llrllrlrr : start.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllrlrrl part_llrllrlrrr

theorem part_llrllrlr : start.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrl part_llrllrlrr

theorem part_llrllrl : start.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l (by decide +kernel) part_llrllrll part_llrllrlr

theorem part_llrllrrll : start.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x758cb64d9a6ce986b4d666b30789ab4e99aa356acd43a435a6b3568d6c33ad1d860
  decide +kernel

theorem part_llrllrrlrl : start.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5356a35a6b984d69b33586cd8356c9b32d72646b636673309ab5a35b039973d0c9e39b432da6b51b4d626e447336e18db619cda33c09b5356a39ad11b5a8db138b9ad16cda26b44d69b36616cda27a3d116cd98d9c6b4d82d6a6ae99136b45cd888dd1a71b35a3d13686b5356a3744f1b88d6a6ae645ad35b4c26d68bd141356a6ccb5a646b4e66b4c20
  decide +kernel

theorem part_llrllrrlrrl : start.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d4da356b53b226af10da9b1b994daa0f45e26b1cd6a2dad44e5a1ccb69ad44d5e88d6c6b615b4d9cc29ce8adb450359d1acd686b3a35a9d06cd8d9b0d9b1cad4d80d6c7615ad399b30a6e8aed146ccd98e71b0ad6b1b34d9b0535ac56d68a1aad9ce1ad85356b63b0a359ac66b365a35a6cad415ad335a6cd8286d35b30ae6b45395a8d69b336615ad366cc29da2b943666cd1ce366c15b3663666cd829ad399b30ae6b6146cd8d66c366c78ae535682b666cd86cd8d5a9b0535b1b3366856b4d99b30a06ad4d68d5a9ad0d6e8a6b51b3ac2b650d9a6b31e2b5363ad15e29ab00
  decide +kernel

theorem part_llrllrrlrrr : start.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6c7a2e4d60d9b1b361b3635a6c0d669b38d9a1ad3666cc0d66c6b4d1b5a8bb44d636b45768a6ad41b34d98e5c9b1e2b94d81ad3666b0d66b340
  decide +kernel

theorem part_llrllrrlrr : start.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrllrrlrrl part_llrllrrlrrr

theorem part_llrllrrlr : start.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrllrrlrl part_llrllrrlrr

theorem part_llrllrrl : start.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l (by decide +kernel) part_llrllrrll part_llrllrrlr

theorem part_llrllrrr : start.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d6c6ce61b33663666ce0366c6cd86cd8d9b06cd8d9b0d9b1b36073366399b30d99a9b33660366c6cd86cd8d9b06cd8d9b0d9b1b3606cce63671acc3671b386cd8d9b01b36366c366c6cd8366c6b361b363726d0399b31accd6706cd8d9b0d9b1b3600d9b19b3366366c6cc366c1b36a3d136669b33661b3606ce9b0e758366c6356a6af191d35cc31b368e40dda1768e89cd68d69ad0cd69ad1ad3673061d3b0b64d69cce61b3619ad3666c8d9b0c0
  decide +kernel

theorem part_llrllrr : start.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r (by decide +kernel) part_llrllrrl part_llrllrrr

theorem part_llrllr : start.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r (by decide +kernel) part_llrllrl part_llrllrr

theorem part_llrll : start.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l (by decide +kernel) part_llrlll part_llrllr

theorem part_llrlrllllll : start.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cad35355b34d166d4b1aad42d35ab4d453a5728d9a69b36316b5989ad4d668b91ad3561d68ba4d996a3a99ac16ab56a626cb34e55a366c56a72b1ab4d582ea91ad33998ad56ad4c50
  decide +kernel

theorem part_llrlrlllllrlllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ab4b75496a98
  decide +kernel

theorem part_llrlrlllllrllllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74b2d65d695a8ceb2d69351d43a34d6965b2b56251ab1eb2d1d51ea1b1b26ab5a56a33acb5a4d4750e8e90d5d2b06b4749cce632d7253aaa54ce99c74ba986c69b2b534b59d15ab1a2baaa51aa8c8
  decide +kernel

theorem part_llrlrlllllrllllrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3d515a9756a334f54535434
  decide +kernel

theorem part_llrlrlllllrllllrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b53a356a55d52a66ad34d95ad153550
  decide +kernel

theorem part_llrlrlllllrllllrlrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x75a74ba4f385e7086cf25e483b0eb3a5c9d8b436792e418ec71ad35a35d8f05ae9e09b35b0b66b4435a6b479c2f384d9ce16ce9e081ad9b0ec361ad69ad1cad1acd68ee169e283660f4b16b66c73660b5b34e6c13671ad985ce356c88d9b1b465a9ab662a3e70e17b1c272d99b5a0b96cd39ac11d2d5a8b5ab44d99b4745ca06b326b959762ce5231b363b19a78a36762ec635a0db1b61d45ad326d8a9d4ab1b638d96cd0b69c6ad91366c745ad32365b3455d2a0d696b1355a9d510
  decide +kernel

theorem part_llrlrlllllrllllrlrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb5a6b46bb1e0bd3c1366b616cd6886b4d68f385e709ae70b5d3c103b1d86c3ad35a395a359ad1d8b3941b3836ce1d9c1d2e93b176236745b326ca8d69d2e91b35b42d9ad136745b3206b35a3666cd0d6873a39596b4e5350e436762d3c51b3b19a1b636c3a8b5a64d9b153a9563b1c6cb6685b8d5b226cd8e8b5a646cb668aba541ad2d626ad4e89b34d58d66c78ad43655a5b368ab654d0ea93a50
  decide +kernel

theorem part_llrlrlllllrllllrlrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlllllrllllrlrlrrll part_llrlrlllllrllllrlrlrrlr

theorem part_llrlrlllllrllllrlrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f618c
  decide +kernel

theorem part_llrlrlllllrllllrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlllllrllllrlrlrrl part_llrlrlllllrllllrlrlrrr

theorem part_llrlrlllllrllllrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrllllrlrlrl part_llrlrlllllrllllrlrlrr

theorem part_llrlrlllllrllllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrlllllrllllrlrll part_llrlrlllllrllllrlrlr

theorem part_llrlrlllllrllllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7ad3a5a79c2f3843674ba41d3b0759ad3b1686ce9720d87d8e17a709d62eb44ec5e886ceb1758833cad4d6a18ec5d9b1b60bb34db04e71ad985b356c88d9c65a9ab662a3d8e17a709ad99b582d6cd36c11d5a2f44d9b196a06c9ad55d8ad48c1eb44cf5898fb1c2f6384ece17589cb568b6ad10e9749d9c2eb1067b166a9d2cd4303b34d59a356a8d9b1b34d03d5a8d8d3953a669ca1ea0
  decide +kernel

theorem part_llrlrlllllrllllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrlllllrllllrlrl part_llrlrlllllrllllrlrr

theorem part_llrlrlllllrllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrlllllrllllrll part_llrlrlllllrllllrlr

theorem part_llrlrlllllrllllrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b356a5d25ab592a5ab5596cb5493356a5d493513359ad19aaad5ac956a924
  decide +kernel

theorem part_llrlrlllllrllllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e363c66d19ce323a66bb0f1e1c360e6cc6d9b078b9358d9568ec5d89cb91b2ad9506cb59a386cea26cd8d9b0d5a5ab5350ea4d46b2d693a8aea546b66c3b360d69d8bb11b32d9936546b4d68d9ac5b3589b32d99035a6b1b335a1b0e746aad5a91c8d9b31b366c1cb4d4e558ec5d89ad1b2ae541b2d66386cc8f1669aa74b3c58f15a874ab2d6b455d2a469a6ab5a4ea283556b92d51ea55436744
  decide +kernel

theorem part_llrlrlllllrllllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b955d5a8cbd148c
  decide +kernel

theorem part_llrlrlllllrllllrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad3a35a55d4a96acd356a54d50
  decide +kernel

theorem part_llrlrlllllrllllrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ec62d6b4d68f8e179c26cd70b66b10d69ad1e62f313ce179c2074cd1d66a6a9b358ec56a0d4766c3b0d69d8bb11b3a2d9936546b4d68d9ac5b3589b3a2d99035a6b1ad686c399ab2d5a91c86cec5e2636762c36c7619729ad8a9d4aa738d5b22d9ab644d9b61974a365a55d2a0d56a4d94e9669aa6cf163c56a1ad2acb5b455ad2a469a1d69ad3cc5e621b35a0ceb35a7628d9ad063a5ad35a37385e709b358b66b10d69ad1e62f3135ce16e7081d8e8d1d66a6a9acd63b15a83643ac5e69b60bcba13b1c6b45b356c88d9c569ad4a8f317989ad9b0b72da11d68bc4d9c56a06c9ad55cad489d2cec578a367633439b1b61974a6b62a752a9d8e356c8b66ad91366d865d28d96a9574a8355a936640
  decide +kernel

theorem part_llrlrlllllrllllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlllllrllllrrrrrl part_llrlrlllllrllllrrrrrr

theorem part_llrlrlllllrllllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrllllrrrrl part_llrlrlllllrllllrrrrr

theorem part_llrlrlllllrllllrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlllllrllllrrrl part_llrlrlllllrllllrrrr

theorem part_llrlrlllllrllllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrlllllrllllrrl part_llrlrlllllrllllrrr

theorem part_llrlrlllllrllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlllllrllllrl part_llrlrlllllrllllrr

theorem part_llrlrlllllrllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrlllllrlllll part_llrlrlllllrllllr

theorem part_llrlrlllllrlllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d399cd8e70d699366c66b4472cd367361a6ad4a1ccd9d2399b8b3541ab52d9a9a0e6b4d595a356a8d9ad1b354236c66cd86ccd8759ac3b0ec61d3a3a7474c1b2cd4d59a1cce72399b439cc7339a0d669a9acd139c6b1b34738d9b0744d6ca6d1b4c6d936a369b41ab649aad4d3566ca9ab0a366d1b1b368d9869ab5929b3399a2d439b1ce1b389b36366c35689b368da6d0d9b46cda0d669ad1366ad1acd46cd68d9ac1d11b639c39c35359ac53666c6ce39869ab592835a86cad4d9a8e355a9574a99ab52b5355ad254d544399a74c66c6c9b362d2d5365aa335a4d6c59b4a5a9b362d35b162d5a45a0
  decide +kernel

theorem part_llrlrlllllrlllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cce4ccd695d299b362d35a535135399a6a72d47634d3ac61c6aba5692728
  decide +kernel

theorem part_llrlrlllllrlllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd8cd66c36670d71b3871ad30e9d1d38e9836c6d661b4d86e6b0f1b06b4ad586ad69358b56935696a89b4d8d8db31b1b30d6a8e5659ad2d352d511ccd39c62e9356c961e3c3c3566c365a9b1a36b1b646ce1b9b0e706b2b65686ccd35a5a2d59366696a88e5a746b49b2e64baa40d5a6ad4750e56a6b51d4ab4b56a55d52a61a399b1acd1d34d9a6b06b5a1ad35a31acd4d9a6b438da46b3399a70cda935ac6721d8cd9a399ce0d5a9ac35a6b46c39c9b1acd1b3639c8e71ac1ab5986ad3569ac383ab3561e1d8c6b56b30d3641b3399a3356a93a5a3568d99b1b363986b546b2cd96696a26ad98b5aa46b52cd06ab95a6a272b4cd95ca6ad0ea88
  decide +kernel

theorem part_llrlrlllllrlllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlllllrlllrlrl part_llrlrlllllrlllrlrr

theorem part_llrlrlllllrlllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlllllrlllrll part_llrlrlllllrlllrlr

theorem part_llrlrlllllrlllrrllllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e336339356d314d68d54d9c6c733631b2e46b46cad48
  decide +kernel

theorem part_llrlrlllllrlllrrlllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x78ed60f683b1d878ee5039d87c1ce3b1e03b1d99a1eb341da3a8ec76719a81cce3a674c0d6b1b46b1cce634e67313674c6c6ce98c358d69749a939b1cc67363989ad2c6cd8cd6935a5ad2235b072cd365a68d68d696b49ac5b26b63635b18da5b48d3564740ed366c6cc1d69b079b360eb641d4e3a70766533b298d86da639c6c6c6a6c36cd9c361ce3634d9836c66d8c3696e563186ad4e355aca4da0
  decide +kernel

theorem part_llrlrlllllrlllrrlllllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x763b4d83c76b03b1e61cec0ec76669ca1d8ecd341d4ce983b1d8798f3076368ec760798db0ece1b5835d303659a6ae4d61b2d86b4e35a4e5c8b5936731b1b398c6b4cd691a72b48e86ad4ea3656b4cb510dae4e1ce334d61d9b361b90e59a6b341b633ac61b52eac631ad8d95ca68db1ce334d94d8355b48d56a46ba4d0
  decide +kernel

theorem part_llrlrlllllrlllrrlllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlllllrlllrrlllllrl part_llrlrlllllrlllrrlllllrr

theorem part_llrlrlllllrlllrrlllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrlllllrlllrrllllll part_llrlrlllllrlllrrlllllr

theorem part_llrlrlllllrlllrrllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d73a370399ad66b40f31bb1ce71a0de583a6c9d8d9a079b8d1b90d6e71a39b303b1e61b568dab500dadc71b3607e173a39c0de6636cd06ecd81ce35ab51ccda80366cd872d968d9a46b399a73360d9b1ad1ab521ba3c366c35a663a761b1b5287670ec6a36738d8e7306ccd68d66c4396cd86ad1d8e359b34366c6680
  decide +kernel

theorem part_llrlrlllllrlllrrllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrlllllrlllrrlllll part_llrlrlllllrlllrrllllr
