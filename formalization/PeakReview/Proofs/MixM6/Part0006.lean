module

public import PeakReview.Proofs.MixM6.Part0005

/-! Mixed root 6, leaves 105954 through 123802 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrrrrr : start.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8f0db1b60e9d86cdb036e1b36366c366c6cd81b70d9b1ad3686cd35a6b4039b38d98763b0ec7607366c6cd86cd8da6d03b1b36366c366c6b4d68036c7387370738d6c6d836635d3a1d3a074ce9b0e67370ec1a6b6c70d81b4dcc3b1c6ce70db0738d9ce1b39c0366c6cd86cd8d9b03a6e61cb9b18f19b369d839b806ccd69b0d6b4c06b9c36673a3839ce1b61b98db0e6e80e66e70db06cd8d9b0da6c6cd81ce35b6386ba740d9b1ad35a1b3635a6b400
  decide +kernel

theorem part_lllrrrrrr : start.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrrl part_lllrrrrrrr

theorem part_lllrrrrr : start.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r (by decide +kernel) part_lllrrrrrl part_lllrrrrrr

theorem part_lllrrrr : start.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r (by decide +kernel) part_lllrrrrl part_lllrrrrr

theorem part_lllrrr : start.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r (by decide +kernel) part_lllrrrl part_lllrrrr

theorem part_lllrr : start.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r (by decide +kernel) part_lllrrl part_lllrrr

theorem part_lllr : start.l.l.l.r.ok :=
  Work.join start.l.l.l.r (by decide +kernel) part_lllrl part_lllrr

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llrlll : start.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x72cd35a8e9d1669ccd6c582d69ab13cad354d69ab515a9d52b505d23b1b58747278b1ce8e8cd9b16b621ad9a366cd835a6a6cb5a439d4743a761ad6a18de31cbc6706b47a31ab4d9a69b28d68d9acb5181d1ab356ed14276a359ad1ad395a15ad35a29aab62ba51ad3656a3c6969ad2ad950eb0b566a9ab4d5a8744d9b6196b4a0b5ba536a10
  decide +kernel

theorem part_llrllrlll : start.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d98d699ad3a1ad3a35a9d035ad35a0e99ab466b4d4d5a68d725b273a2b5906acead5035a5aa6cb9365c8d9b16b21b56a6ad41cae4d95a8d4d5a983666cc6b35a3566a1b361d689acd4d59a9ab350d6b50ec46b535a35729ad0e66c5b638d88d69ab5a61d60d6a6ae6475a0d9b615ca6ad1ad366a2bb14e5687335a6b60dc358b5a6a66b4d5aa1ce1a91ad53b4665b568d3231aad53665aca3ad00
  decide +kernel

theorem part_llrllrllrllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccd9c3674e82d99b31b363644d69ad85cd688e56a6b1cad4d586dc535a8d9b459b285ab59359972d34c26ab563a66ad0b5a6acd6610d6c696ccd6998d9a753a3609d8cb99acc6ce9d047534e9a3595b28ce5a67363c2d686b9c2d723599b89b37046b358d5a9ad20e5a6ad19ad3568e5a66ccc82355a9aad46ad358b59a90da6b61729ad1ad356a2dc53c5a1acd4d5b30b9b464da6b585b62365accc6b4ccdc5c9b1a86b3668e1ad3599b323d111acd696b20
  decide +kernel

theorem part_llrllrllrlllrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3366c4d9b16ccc8e9b61c4d6c6b36646cda236666ce3631ce3636399ce1ad05ace636c26b3663669b4cc2d9ac643731adb06cd68d69ad416d8d70d9ce09b34d66c359b1b8cd682e9ad86d8474da398da66b1acd82d66b544e6669b8d363586e34e635a8d99b346b505b36366c20d56a9ab51d2cec58b57290
  decide +kernel

theorem part_llrllrllrlllrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36c2b5366d856a372569b364ad0e65d2732ec45acb4e59688
  decide +kernel

theorem part_llrllrllrlllrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b39c362e71ad35ce06ce741ce359ab43673a04d9b1a5b4e35b26c6ad4366c753a8e7408e9d1b6619cea368c6cce71cd8366cd30db18d66b1b3586cd6306753a3ab43665a6b32d0ce746e27386cb7139b46e21ab64d7388d696b39b086ad4d66a3569ab46ad6408
  decide +kernel

theorem part_llrllrllrlllrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4e8d66cec26b710e71b5a3ac0b6666e38d8d86e38d68e71b89b8f06ad4139c5ae4d89b2ea7446cd359b0d66c78b5358235cc746c6b63668c6d3b23369ad446cb5358da35a6b18d9b32732d91b1ab64d96b2306b4d9a71a35a6ad93a3436b4cd91b5905cda374398da6b1b27368dc4366b1b27368e6d06d35a6b1b20d69ab51ab5356a09ba33713671c8d6a6ad19b4d5b226cd636d10d6d4ec8c6e7511ab4cda6b44d63673626a0b969ac6e8e4d8c7368f1368d6366b6173626e8e46ad410
  decide +kernel

theorem part_llrllrllrlllrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrllrllrlllrrrl part_llrllrllrlllrrrr

theorem part_llrllrllrlllrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrllrllrlllrrl part_llrllrllrlllrrr

theorem part_llrllrllrlllr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrllrllrlllrl part_llrllrllrlllrr

theorem part_llrllrllrlll : start.l.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllrllrllll part_llrllrllrlllr

theorem part_llrllrllrllr : start.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd6c9ad90dd3a8367326b64738d9b0e71ccd82763a8d9b31b39c10d9b63626e711d38b5b361b584e99b398d9ac20d5a9ab51b2b53656a1ad35a2d6c9ad910e9ad86d35b073c1ad63666b4d835a6b50e6b474d681b636c3669ad0e9d1b535b20da71b362732d6473a366c26cd698d9ce2359b441cad3568d5a6ad0e659ccb16d8b36c58837389d1d3a2d6c6ce61356e886b9c4e8d96cd4da26ba7441ad35a35a6b0d9b16d3621cd336d17898e7173626d1ad8d9cc2e53745e20d5a9ab1acd2d5a40
  decide +kernel

theorem part_llrllrllrll : start.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllrllrlll part_llrllrllrllr

theorem part_llrllrllrlrll : start.l.l.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x768b934b6b45c9a935ac6ccd66a16b362768b916b366359ac6acd60b66ad44dad1722366ac78b4cdb16a684
  decide +kernel

theorem part_llrllrllrlrlr : start.l.l.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccb669366c5acd88d669ab5135a9ab591b35a2359b1cb4d86e8b9358e9ad45e29cb505ab64d96b4c89ad3666cc2d69b3510d66c6e8b93586b9368d69d916d8a73a2f105ab64d9734cc26ccd9a366c72d360b59b31b34d446d35a8b6d13745c8d6a6ad91b3626e8f11b0d6c9b2d646d35b09ba36d06ad46cd98d9a6cd82d69ad44da9ad646cd6c2356a0b666e8e4d86e8e4da366d1729b8b906d84d66c72b53586e2b94e5a39ad856d8a72b505ab64d65ad3220d6ad4d60d6a6ad91ca7391b5356a2db4536d1a86cd4d5a8b9b4535a9ab51ca35b1b39a61c5ae36629ad356a2db141d0
  decide +kernel

theorem part_llrllrllrlrl : start.l.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrllrlrll part_llrllrllrlrlr

theorem part_llrllrllrlrr : start.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7368d6a6ad90dc35b2732d991ad8d66cc26da8dad40db2751b366366ce09ccda9ab50738b66c4e65b4e23669a9ab51356c9ab991ad359b3083569a6b4d6356a0e719cda39ad0d87368da6b4370d6a6cb591ca6da37106acd5a9ac0da65cb9326adb44ccda6b616cd689cb461ad366b4c30
  decide +kernel

theorem part_llrllrllrlr : start.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrllrlrl part_llrllrllrlrr

theorem part_llrllrllrl : start.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllrllrll part_llrllrllrlr

theorem part_llrllrllrrl : start.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b5a33b14e6764e874ce5d06cb64e5c8d9b17388396c9a6ca734d4e5a732366cd85b3620d6d6327a646b535a356a6b432d5a9aad5191aa74ba4d5a8d47a62d3a64d59ab5195ad6328d50
  decide +kernel

theorem part_llrllrllrrrll : start.l.l.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d53a8d9a656ca35369d85cd68978ad46b4e66b42d69b3584bac578a1ab66c6b584b6d3b05366b466b356395a9b2b5056b335a6d35a0a0
  decide +kernel

theorem part_llrllrllrrrlr : start.l.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ec64cf4c93a5a6cad4656b356328d64e71b4d86ce9c16b635a35a7392d909ae635cc2d6cc6ce35ac119e8bc4d68e6b46da25cad4374ec25bc51accd6c6cd82b66d6850b5c969e8b744b5a47368b9b44e722d6c6cdb05ad8d989ba2dd1113666cd61b538d95a85b335a396c6b4b58226d8cb5a6e64bc91ace9c6c13a65ccda70d9ae08d5a8ea6749b3632b66519b63b0b6c6cd84b9c5cda24d9b1b3616cd8d9a26d366c2da6cd846c35d8e27b191b1b3635356a2d6c6c6cd84d681738d95a8ce5c96a6d8b6d12d691e992f24e9b1b3456b52826b40
  decide +kernel

theorem part_llrllrllrrrl : start.l.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrllrllrrrll part_llrllrllrrrlr

theorem part_llrllrllrrrr : start.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd636a6d0d66b46ad0dd3a27646c7638b99b386ce704d9ad35cc23586e64e8d98d5b398d6c26bb1d11b4e80da7474e86d3a35a1b5358d56e8a6ad435a9ad1aba714d6a80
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
  apply Work.checked _ 0x6b4d666b4c399cc6ccd69838d69d3361d33698d699ad306f035a6b46b4d687aad50e398bd5a87b06c46b4d8d69ad0d9b16cd886b4ec656ca35a6ad41ad335a63d1c6c5cd88d69b46b4e86cd8b66c4359aad46b4d5a80d99b31b33661b361a6ccd98d666b35a0d9b0f446cd8d66c3665b348f6a0e9b51e0d66b46b35a1b362d6c46da3ab506b4d5a8ed00
  decide +kernel

theorem part_llrllrlrrl : start.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce8d669acd46b4d68d69ad03a6b986b4d5a366c6b4d40d9d3a1b5acd40d6f0c733753a8781acd4d5a8d69ad1ad35a06b63673c30d69ad1ad358d66a06ad4d69d33439ad1d6039c6b4d68d69ad0d9b16ce621aec6366d8e0d69ac6b4d686cd8b66c41b8d69ad1ad3586cd8b66c439d1acd359a8d9a5b36206cec70e66e63835a6b46b4d6873398b66c435cf0c733674e86e06b4d68e569ab4359b19b2d358835d31ae986b4d635a6b0d9b16cd886b4d9b930d69a9ab51b362d9b100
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
  apply Work.checked _ 0x1d632d93669b3a61ad3599acc1e26ad3a66a8d5ab350e90d69ab568e8ceb4660
  decide +kernel

theorem part_llrllrrlrl : start.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5356a3a6b44d69b33586b60d5a9b32d6991ab5a26b5a3a0e65cf0c9e8e6b50cb69ab51b4d626d11ad8d99e3309b5356a36d11b5a8f132dad17626a4d69b336616cd89e8e45b358d9a6cd0b66ad44dad17223666cc6d68cd36c5c9ac1356a6b2d591b5a20
  decide +kernel

theorem part_llrllrrlrrl : start.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d4da356b53b226af10da9b1b994daa0f45e26b1cd5a8b6b513968732da6b51357a235cc6b9856b4e66cc29ce8adb450359d1acd686b3a35a9d06cd8d9b0d9b1cad4d80d6c7615ad399b30a6e8aed146ccd98e71b0ad6b1b34d9b0535ac56d68a1aad9ce1ad85356b63b0a359ac66b365a3a5a6cad415ad335a6cd8286d35b30ae6b45395a8d69b336615ad366cc29da2b943666cd1b38d9b056ccd98d9b1b360a6b4e66cc2b9ad851b36359b0d5a9b1e2b94d5a0ad99b361acd8d5a9b0535b1b3366856b4d99b30a06ad4d68d5a9ad0d6e8a6b51b3ac2b650d9a6b31e2b5363ad15e29ab00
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
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d6c6ce61b33663666ce0366c6cd86cd8d9b06cd8d9b0d9b1b36073366399b30d99a9b33660366c6cd86cd8d9b06cd8d9b0d9b1b3606cce63671acc3671b386cd8d9b01b36366c366c6cd8366c6b361b363726d0399b31accd6706cd8d9b0d9b1b3600d9b19b3366366c6cc366c1b36a3d136669b33661b3606ce9b0e758366c6356a6af191d35a31b368e40dda1768e89cd68d69ad0cd69ad1ad3673061d32d4d69cce61b3619ad3666a35b0c0
  decide +kernel

theorem part_llrllrr : start.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r (by decide +kernel) part_llrllrrl part_llrllrrr

theorem part_llrllr : start.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r (by decide +kernel) part_llrllrl part_llrllrr

theorem part_llrll : start.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l (by decide +kernel) part_llrlll part_llrllr

theorem part_llrlrll : start.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738d8d68d64d6c9ad86d3686ce61acd8e0d65b68d5cc8d9d0c72d32d969b2e460d6c6a738d8e66c3669b06e32d5cb9320d68d969b361ab4d9b06ccd9b06e8dd0c6ad9b0d69b360d6b4d0e744798f0e9c5b8c369d8732e71835a35b631ccdc6781ad0d5a6d2d91ad1ad3568e81ad35b0d6c6d0da6c72e435c731ad835a6cd86cd366c1ad35a8d96b486d68db435ad036d1ae646d3d06b47638e719e30da761cce39c60d6e06d2da4da69ad0d6a35a5ac9b363535a5a1ad6806d8ea6c0d7aa99a64d3b145b3a7436695ce29d546b2b66c53196b4e695ca3715a6b4ada50c9ad2ba99b14759933b2635aa2e6c65b8a6ad6946cccb9b1a4eaa86b5a13ad3208
  decide +kernel

theorem part_llrlrlrl : start.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d695cd8a675a5315e2b4d695b8a39b15e29d69429aaba99a51ad2b5a573629d5476694c53aa82ec6b4e568d69b8ad42b66b1acd614d5a5ab94c56ab564a3c569b34adc51ce2b53556cd2856b4d5a35a6e2b429d4cd2b5696ad4c504
  decide +kernel

theorem part_llrlrlrr : start.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7334e718d9b0d99b31b360e8d9b139c5b26cd86cb64d9b05d4f42399ac79b06b8e62da6d846adac3665b8d886a763371ad1b60f387874da2dc6b40d686b4d5a3359ad18356c9ad86d4da1ad86cd89b2d9366c365b26cd835b0d9b11b6356cc8d9d42ec7706d8dc2e7461b4f30e65b4dc21ad0d969b2d16b4d968d680d68d6ce1ab66c16e2763b0b46e635d8c35a3d1b0d9b16b621b2cd9b0d969b360e8e9d44dac6b6616c8e67368f076339c66d81ad1d3730d686b35a3a366c41ad0
  decide +kernel

theorem part_llrlrlr : start.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlrl part_llrlrlrr

theorem part_llrlrl : start.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l (by decide +kernel) part_llrlrll part_llrlrlr

theorem part_llrlrrllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e70db8c398d6751c9a736c39c39b46cdcc0d7472e1b3535c83669b1b38dc366c6c366c6c1ea836673639c1d4d5d1d381d99a3e00d9d2cd2d59a46d1b3631d8ce61ad658b5a4d686e63730d8d9b1b4399cc2d9ac5b3626cd8b644f4c761b1ab671356cd88d5a8738d8e751b816ce2d39c5a2d966cd8b44d5a6cb466b367168c235728d9a6c9b325b2d9356a26cdc716cd88d6a366ad46b4366b46b61cd82d66cd2d16cd589b3562d9b111ad0d6c69ae6361cb5358db466cd8c733981a6b6389ccd335a6b43350d6a6ad1726b4d96c8b6916b4b35a6cb91689b3635729ab50db4334d5a6b1940
  decide +kernel

theorem part_llrlrrlllllr : start.l.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1aceb9c1b39a6874e1f0b9c786d8e6c366d80dce3c1cce783669b1b6366b00365b326d362d6c9b11acd5c86ab54d731b45b2d935a23572c1b356c8e71366ad646c86cb5369b16ce233566b362d9136cb51a9ad968c1b362d5b26b644d9b16d936a2365c9b2e4365ce361ad91738b59b2c4d99ce226b66c36cc2e666cb358c6cce9b4611b2cd9683665b4e26cd8b69b11b36369b426cd8b5b1b44da6c5b2d98d6c88d9c6cd8435a6b45b3626b4d68b66c46c6b4d68b5a4d6a6b916cd88c6d362d9c4d69b45b36235c935a6b16cd26cb64d96c8b66c4680
  decide +kernel

theorem part_llrlrrlllll : start.l.l.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrllllll part_llrlrrlllllr

theorem part_llrlrrllllrll : start.l.l.r.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad2d993656a2d9b1365ce25ad49ab658b5a916b35a22d5a6a5a6b52d6935a5b322d6c44d6696a6b52d993665b22d69ac45b365a9ab16b2235a5c9ad4ba439b16e25b2b6526cb3658b659ce2c45b35a272cb657293715e296cd8b39b148b66b445b2b652d56ca4d56cd8b16ad6588b66b44d95b296cad949b362cd9b162d9b166cd8b116cd6889b2cdc58b566cd8b13566ad16b359688b5a6b44dc59b38b45b362d366c5a26ad3568b67169b38b9116b4d688b66cb16cd626cd62d9b116b4d6a26cd8b4d9b168b66c5a6cd8b44d9b169b368b916cb366c5c88b5a6b9111ab52d9357296b520
  decide +kernel
