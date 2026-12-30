module

public import PeakReview.Proofs.MixM4.Part0016

/-! Mixed root 4, leaves 332522 through 352289 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrlrlrrllll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7ce2e71e13999b1d3663606ae713a6ad81e26cdb1b278f05ace36709cb69c3ce0d99b0d5b361dc6e06e362dc680f8f0b5c784d9c72731d9b436639c700e71e074d5b0cd39d91b5a1d4e0d9c7274e1d9a3998e5b4da1e607536cce41b53573983a1ad96cd89b34e66c0ea79c46d366c00
  decide +kernel

theorem part_lllrrrlrlrrlllr : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7a9e1b4d9b0b66cd135c6b61b361b35b0d9b3407c71e16d8e4ec7827638d98d96ce1ae706cd3580738f073a339c723b1e0d5b266b4d31b36366d0da6a0f29e46d34db1b22d666b3135c6d1b2da6b06cd371a86cd356cd83669b63900f2b91d5a3b07ca3d5601d8d98e9c39b366c366e0356b1ae0e56c6ce398e9c1cdac0f16cb6698d9b1b0765b26b366c039b366c366b6075b06b89e70d9b0e573360eb46b4e66c35a6b4d80e56cce46ae81ba3c33ba1366c6a6d351cc9b362d9b1b26a8e99ad3400
  decide +kernel

theorem part_lllrrrlrlrrlll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lllrrrlrlrrllll part_lllrrrlrlrrlllr

theorem part_lllrrrlrlrrllr : start.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab4d8cd4ea6cd8d9b0d6c6cd81d2d9b1b361b2d9b01b3364ec75c0e6a763b40738d8e71c35b361da703ad1ccd1cb59b0ecd980d5b38e46b3b361d38dc00d56ae746d36686cd86ce760f035ce356c6b66c0d9cf0375b0ecd078ea00dd8e8d9d831bb8989cd4ccd5990dcb66743d235a675b1b606b671b40ddb18c1f491aeb3666cc1d6c1dac3b5a06d6634e6a0eb3869d4d1a1b50
  decide +kernel

theorem part_lllrrrlrlrrll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllrrrlrlrrlll part_lllrrrlrlrrllr

theorem part_lllrrrlrlrrlr : start.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6bca72b6721788d5d8c9c6cd8d68ec7836d383b1b361e63ad81ad3a3b1ad80db4c5ae63a3b1ad83d207e288fca28f4ec8da6cd835b27831f8e27b1d8476663a9b363670d981e64f388d6c6d3607381e2b671c8d6c7334d87a1e89d6c9b50dc6c0756c9b6853ba640
  decide +kernel

theorem part_lllrrrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllrrrlrlrrll part_lllrrrlrlrrlr

theorem part_lllrrrlrlrrrl : start.l.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x766d4ea39d686b39a1ce39c079c5d1d9a3ac36c7839d1e3c01ce70f06b6cb4d9ce1b603d3a367387a0367386e701e71b636c1b39c1aec760f1b80d5a766c3b3681dc6d9b01b668d6639a83a9f11e34f1a2d66b1359b1ad9b0734ec721acd6cd8365b4d01e72785cd36c2766c3b3583c761e0db361d9b07634f1d200ece70e70e66c1d9c6c6cc1b4e71b0d6a69d1ce356cc39b0366b4d93a8f1d686ccda68738e7000fc717326ccf1ec0e5e3c03569e2e60f1e0eae371c730759ac1b8f03ce35a1acc758d86ad1aa9f1e178f09ae39b0da70f1e0ecd8738d6878f0f00e578e26ae4d66678e01d38e8cd3e3c2e713b347587363d60738f476807c717326ccf1e0e5cf0003b9c785ce70e73821de3c2f387840
  decide +kernel

theorem part_lllrrrlrlrrrr : start.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7e3c2e71e139c7361ad3c1e3c1d9b0e71b360e71e01e8af51e84e5726b4dc3c63c701e3c1d9c785b389ad9b0ecd839c7836c766c1b3399c03e3d682f1e139c6cd86b4e6878f0766c39c6b439c7803c781cad66c6d30e71c6e2766c35c73603a9b66720db5a71a18f8e2e71e13671c9b1d8d9c36701caf1c4e9cae700e66c738e1d9b0ecd6075a3ac35acd8766c06b99b1ce38359d68e66c06cb35c6cd86b4f03599a766c39c6cd80f8a766c70ec81e71e1732e709da3b360e71e0d6c72d9b07339c03e3c2e71e1359b61b4c738766c35c6d839c78003b2bd86c4d5c9accd3c702f11ea75b1b43a1c5caf1c4dc9b4e34f1c083f15e3c21df140
  decide +kernel

theorem part_lllrrrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllrrrlrlrrrl part_lllrrrlrlrrrr

theorem part_lllrrrlrlrr : start.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrrl part_lllrrrlrlrrr

theorem part_lllrrrlrlr : start.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrl part_lllrrrlrlrr

theorem part_lllrrrlrl : start.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllrrrlrll part_lllrrrlrlr

theorem part_lllrrrlrrlll : start.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab356cd836366c9b3351366c761b36360d9b1a6cec1ad35a3660d966cd8c6cb366c6cd81aab71ad8c6b4cda0d5d9a1b35835a669acb4365b26c5ab35689ab5362d90d6ccd6c1b986ad1ab66c36635a1ab535911d8e3a55ad38a6aad486cd8d8d9b0d99b1b343999a6cd86ac6cd68d9b06cd56a364d9ac6cd80d9738e706ccb66cc06cad94d68d5aa6b435a6c6cda06ad2cd8d966cd8c3573319ab6346cb4d645acd8d66b0d9b08d9b4d2d62d5a990d9b19b36361ad3635a1ad8b59365a8d96a6b06cd9366360d96b4c6ad980
  decide +kernel

theorem part_lllrrrlrrllrll : start.l.l.l.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b362d66ac4d696cd88d5ad26b90d6a6d16d4e88b9969ab1b32d4d6c86cd8d5a16cd8b59ac4d696cd21ad2e666ac4d96b522d9a6c9acd6844d96cd89ad91b4c6d36c2e645b362d69365b2365b26c35b26b4d16b5a36888
  decide +kernel

theorem part_lllrrrlrrllrlrl : start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x738
  decide +kernel

theorem part_lllrrrlrrllrlrrl : start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad3568d569ccad50d66b46b35a0d5a9acd686d6a0d569ad1cb39989ad368d69ad06b358d69ad0da6ad40d69b4cad51b355aa1b35a366c1b3568d9ad0d9ac6cd81b38d3671a34d99a6cd8d9c1a8e55a9ab46d9634359ac5b2d395a26b4d68d69ad00
  decide +kernel

theorem part_lllrrrlrrllrlrrr : start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6da362e64da6c5cc8b5a6cd86cd685b63626ad935ad0b69b113995a9ce2b546e8cae6536c6c573283569aad1ccad53995a86b4d68d5a6ad03999b316d36398d9b1cc351b3352d9c69ce3461aad96a5366c5ab3588366c69a6b35a63666e07336316ab66c356cd68359ac26b4cb535a66d85b63622d9b19acc91b4cb5366c5cc8b5b3619ae624d569ccad46ab521b4d9ac36c3670d9b1b4d8359ad8c6ccda1b4cda36643671a6da36398736334d9d31b3603656cd26ccb5990e66738d16cd8e63665cc346ad98b999b334610
  decide +kernel

theorem part_lllrrrlrrllrlrr : start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllrrrlrrllrlrrl part_lllrrrlrrllrlrrr

theorem part_lllrrrlrrllrlr : start.l.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllrrrlrrllrlrl part_lllrrrlrrllrlrr

theorem part_lllrrrlrrllrl : start.l.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrrrlrrllrll part_lllrrrlrrllrlr

theorem part_lllrrrlrrllrr : start.l.l.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccb5992d59366ab4635696c9b35a30d699b46d31ab4d8d9c15b3535366c6cd8349b32e536717322d5b3616b67091ccb53996a2d996ca6cd8b6644d66b16ae64da20b66c6cd9b186cd8d9a8cd6364b665b326ab54691a35659b16cb3626ad4d996a2d6cc5b4935a5ab22d9b174b49b362d911b366366cc355a966c6b2cd82359ab1ad1b3615b3635b0d68a6b3635a6b4366c6b3582b5a6cd86cd6851aad954d65ab46b46b3615acd635a366c286aab54d69b361ad15b68ca35a6caad6c540
  decide +kernel

theorem part_lllrrrlrrllr : start.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllrrrlrrllrl part_lllrrrlrrllrr

theorem part_lllrrrlrrll : start.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllrrrlrrlll part_lllrrrlrrllr

theorem part_lllrrrlrrlrlll : start.l.l.l.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d8d935b0d6ad19b35636c0d999b32d9c1ab586b69c6c36cd61b3072e4d8d9b0d5a9b1acd606c6cb64e65a8d5a6b643566cb1b62da8383d1e1b2d539c5b235b0d66669b60366ad1b361b3635b06cd8ec3671b06ccb536716c8b5b361b31ab51356732d16ccb5235731ac5ae64da26acd68d9ab406cd98d99a8d5a69a66d1acd2e035b15ad8a6ad472e4d96c89ace5b22b59b2d914e56a35b256b64a6cad940
  decide +kernel

theorem part_lllrrrlrrlrllrl : start.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cdb462b66d68c539b45735a28d696b49ad8b66c44d69ad1b5a1ad35a35a6b415ad35a36b435a6b46b4d6829ae4d6c8ad6c9ad9146cd692b66b494e59cb915b2e365ad30a0
  decide +kernel

theorem part_lllrrrlrrlrllrr : start.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ab99b5a5c8e0d999b358d9b035766b63b035b19ccd81f83a1b33635a364e66a686cdb18d8d9b631b0d9ac5b3588d9b1ad0d9b1b1b361a6cd8d8d9a346b64d96cc335b26b6446b3366cc6359b36630366c1ad99ace60ed8c366cd0d999aa8d5a6cb646e4dc86b4d60d99cad3580eb9875a1aae6731b1ab526ce60d69ccd6b4700d9b1b361b36361b363663566cd1b06ba761b38d835b3635a0d5a6c5b3626cd8b66c43a71b31b326b34da6b0d669b4d830d565a6b635b0d9b0d69ad1369b1b1a46cccd366cd2d990365a6a6cd6c35a36366616cd34d699a26b369996a8d9aab54074cd98d96a35ab52b66c1ad99d2d3600
  decide +kernel

theorem part_lllrrrlrrlrllr : start.l.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lllrrrlrrlrllrl part_lllrrrlrrlrllrr

theorem part_lllrrrlrrlrll : start.l.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllrrrlrrlrlll part_lllrrrlrrlrllr

theorem part_lllrrrlrrlrlr : start.l.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cdd1e839c36cd986d99b341b0d69cae51d86cd6c95ad928ec0da6ad1d86b66c6cec6c0d8768cd9b2b651d80
  decide +kernel

theorem part_lllrrrlrrlrl : start.l.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lllrrrlrrlrll part_lllrrrlrrlrlr

theorem part_lllrrrlrrlrrll : start.l.l.l.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x732d3658b69b17326d38b644d59ac5ce2d9365a23659ac6ad8d626ad39969ac0d96ccd626ad6916b366c35b342366c5ad26b4da2da711b3356cd836c1b368b664da716c8d666b26cd742d9b105b2da365a359b2d90d5cc6b1ad3996a09b4e34e65a3665b386cae643666cc6ce363996c0d6c9ad90b5a5b336589b36365a6b0436716a6b46cad9c4d5686acd636716c9ad06cd59ac36b41b34b59b13596cd88d6a9b506ce2d93996a2d596a6cd8b6711355b326cad1ab664da88d996a6b46ccd636589ab356359ab50359a96ce34e65a346b358d99b3185b34d66c359b36083ad27590
  decide +kernel

theorem part_lllrrrlrrlrrlrl : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72b94b656ca6c3656ca6738ae714d5a0
  decide +kernel

theorem part_lllrrrlrrlrrlrrll : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b636366c35b18d99b1b1b0d9ac66cd8d9b07386b4d9b0d9ad8360b55b366c1b33635a1ad366c35a6cd8135a665aa9b36366c369cc362d9ad1b4646b366c6b46b16cd8cd20d69996cd89ad68db0cb67146ab4d6c731ad1b17363321b32d4d995b28d9ad32b540d69b3586b5a1b4e1b4d98db1b06cd8cd6c6b60d69ad86b435a66cd86b4d9a81b8cd36c6c730e66c69a6cd8cd9b360db1b01b2e4d8b65b26c4d96c9b1738b64d621b38d3671a364d9ad1b86d31ad368d9c1b3630e65a9b2d1ad68d8b99369b173208
  decide +kernel

theorem part_lllrrrlrrlrrlrrlr : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd68db0cb6714db1b15cca366c6cd86b4d6c1b16cd68db0c9ad366b0d9ad432dac6d1436715b3626ce2b651b4db0da34b5a9b135ad1b6196ce28366c5ce26ab991b4e2b69b136715b286ce2e639c5a8d9b16cc9b2b6710399a7331b26d68da398d9b1cc366c51ccad5365a8d9c6c6ce361ad21ab4d68e65a6cb44d69ad1aad35680
  decide +kernel

theorem part_lllrrrlrrlrrlrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lllrrrlrrlrrlrrll part_lllrrrlrrlrrlrrlr

theorem part_lllrrrlrrlrrlrrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74d3534d969b35a31ad636c35a6b603599e366d8c0d6cd8d9b0d99b381ad6c6c1ad99b360d9a6b035b16b626cb646b4da5b486cb2d64d96c8d6c9ad90366cc366cd1b1b35386b636c35a6b60d8e71b6186b66d8c6cda0d9b4da06accd4d9b361b3619b4c8db1b1b346c733634d06b60d9b16a6cd6366b06cd9ac35b06d8e39b0da6c46b38d66b635b03a6d86d1ad35a26b4cd21b4d9b0d6d0d98da6cd6c1b6360d9b1b361ad8d986d398d86b4cda6b0d969b366c01b8b71363656ca6b4366d17389ad1acd8b66c4d97209ad68da398d69ad1d383566b4c6e3706cce2d9b10d9c66ce346cd68da3663569ad61b380d6672d361ad36365b26c0e0
  decide +kernel

theorem part_lllrrrlrrlrrlrrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d66b4366cd60db1b0d696cd89b359ac1b6368366c6cd86c2d9ad1b61b3635b06d3a39d06ab65359ac6cd88d69b3626cd681b36366c366c135a6b3586cd9a8716b58da29b359ac35ad0ada6c51b35a366b0d9b1b360e70d69b361b35b06c359ac6cd89ad359ad06c6cd66b0d6b4308db1b15cca6ce2b651b4e366d0e366c6366c9b616d3889b38ad9b13995a8d6b46d865b38a6d8d8ae65036c6d1b1b36361ad2d4da6b35836c6d0e71c6ce21ccce6635ad1b4731b3639c06cad694d95ad3621b33662da71b1b4e361a8d697333998d08
  decide +kernel

theorem part_lllrrrlrrlrrlrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lllrrrlrrlrrlrrrl part_lllrrrlrrlrrlrrrr

theorem part_lllrrrlrrlrrlrr : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllrrrlrrlrrlrrl part_lllrrrlrrlrrlrrr

theorem part_lllrrrlrrlrrlr : start.l.l.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllrrrlrrlrrlrl part_lllrrrlrrlrrlrr

theorem part_lllrrrlrrlrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lllrrrlrrlrrll part_lllrrrlrrlrrlr

theorem part_lllrrrlrrlrrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ae58ec366d2e474e0bb1c6d70d84d695b29b362b9c51b366d16c8c6acd8b67135a9b45cc8d6d2734cad6505cb4d968d9b2b943566ac72d39c5a822d965a9b633a635a6cd8b5b11ccd82d6b1d86cda5c8e9c118d69b38b646d3721ad4d8d5a16cd62e9c4d6696c86ce2d93995aa35a6b4cad50d59ab1b38b9936716c82d9b1ad355a1b36359b045aad35a6b4738d86b366c2d5b3235a16b4d9c5b2366b435a9b1ab5088
  decide +kernel

theorem part_lllrrrlrrlrrrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad4cd69ad0d5a99b2b6535a0
  decide +kernel

theorem part_lllrrrlrrlrrrrrl : start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd96a65ab28d9ad0d9aab546cd8366cd2d646cd86cd56366c0d9b1b361ad8d6c19b3635b0d9b309acd68d9366b1b3582d9a6cd61b366c117633668d8d9a6a68d9b3631cc6cd8cd9b1b360d09ad8d98d68adb194d6b1b361b35b056d68d8a366966cd8cd9c6c31aab66c6d87336111b368da2b66535ad1b456cca366696ac9b36335a6b60b5b46e113956cc9ccad51aad5366d1b456cca0366cd8c6d8cec6c1b3663666c8d66b0d9b0d956a4b6cd9a1a76335316ad26b4cb54b640
  decide +kernel

theorem part_lllrrrlrrlrrrrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd9b16b48b569359b364e2d6a646b2359b2b946b26cd656cd235ac0e676386cd86cd62d9935a6b46b236c5d89acd635ad01ad8d6c366c1b36358d9a5acd839c6d3681b3636c366c6cd83636c746cd8db0635a6d1b35686b368d9b41b1acd6366b4366a6cd60c39a6a69b2cd9b18d66cd8d6c06b4d68e6c736016cd8cd6c4dac726b4dac1733708d696c9ab3638d66c60e99b3616cda26b366b0d6b42da6c46b4cd64db1d1b3636c19d33674208d55a9b6cd0e63b19a9a68db1b1b4da30e8db3636871ccc6cb33598d610
  decide +kernel

theorem part_lllrrrlrrlrrrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrlrrlrrrrrl part_lllrrrlrrlrrrrrr

theorem part_lllrrrlrrlrrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllrrrlrrlrrrrl part_lllrrrlrrlrrrrr

theorem part_lllrrrlrrlrrr : start.l.l.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lllrrrlrrlrrrl part_lllrrrlrrlrrrr

theorem part_lllrrrlrrlrr : start.l.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lllrrrlrrlrrl part_lllrrrlrrlrrr

theorem part_lllrrrlrrlr : start.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllrrrlrrlrl part_lllrrrlrrlrr

theorem part_lllrrrlrrl : start.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllrrrlrrll part_lllrrrlrrlr

theorem part_lllrrrlrrrllll : start.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b2b35cc371b1a9b4a8db1ad6986ce1b639cb4e8361b3646b61b38d9b319b38ce66c30d9b0ea6cb4d9a1d63599b341b4ea0d99c9b4c3a0f475cc1aae8d9666b603b3661d9b363073a8d9b0e6c39d1da1c35a65a72c3a71cecd81cce1d4d9a3986b4d8b64d96076cd8360d726b43a9d15ab53629aaad5a96c9b2c1d9b0ecd835b1b1b31b361b34d366c0d9b0ea6ad9a1d4ecd0753a835a99b4c6b4c33b361d38d986b2d9b0d6cd81ba8d86cd3b0d696cd983a9d06ad93635a70d69b0475b0eb4366c66a746cd8b521ce3b361d83b361c6ce63983575a1aad9b0753a1b3349b358b64d9686ad9ac366639b2354d9b169b2c0ecd8738e46cad381b4cd98d96cc0
  decide +kernel

theorem part_lllrrrlrrrlllr : start.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73b360d5d9b0370eccd1d8e351366c6e1b3630d5ce3b1c1ab66cc1cc7332d949b35a36c366c6c0
  decide +kernel

theorem part_lllrrrlrrrlll : start.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lllrrrlrrrllll part_lllrrrlrrrlllr

theorem part_lllrrrlrrrllrlll : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae4d68
  decide +kernel

theorem part_lllrrrlrrrllrllrl : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd68d8b71a4d6c6b61cda16d36c362366c666b4cc6cd8d9b0da6d0cdb1b361ce18356a6cad46b39b196d2836656a9b8e2e546cab54e9b46d16ce286b5368d66ad40d69b361b61b6386cd8d9c1b31b36366c366b43a6d86e0da6c6cdb0356a6c1cb36668d36c6726cd8d98687334e6634d9c6c6cc6cd8e706cc359ab1cad3656a035b19ad1b34c6cd686ab66c1b3656a39c7381b399b199acca366acd50d9ab46cd81ad8d6c3a68d9b1a35c6c6cd8cd9b40d9ac6b4c6d9b0dc6c0d5b36363661ad9b0db4c0d9b16b4d89ad3635a6c0da6c6d1b31b366366c6c1ad31b34cd366c6d3370366c646cb3667234d6cd8791b300
  decide +kernel

theorem part_lllrrrlrrrllrllrrll : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd8cd969b330d69ac73a0d9b1b361b4d6c1ce26cd6c370da6d0355b361d9b3306cd8d9b0d69b0d98b5b1ad873346cc839d1b36366c1b36366c369b60738cd9ad8366c6e074e398e71b360d666cd86ad9cc03696b49ad16ad935a26ccb664d68b5a9ad10d9b1d1b36366c1ad366c366b41b638d9b0da6d3074e366c70d9b1c6d8d8366c66b361b2d9b01b4d6c368da635b1c6d36c1cd8d8399b1b1acc738d8d699b3601b2d9358b65b26b44d996c9b16ad4d620
  decide +kernel

theorem part_lllrrrlrrrllrllrrlr : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd2d3b361d9b06cd8ec1b363b0d9b1b0395d9b307638d983666c6cd1b3631b2d0d9b316cd6989b362d9b116ab64d65b3226ab54d95b28d5a90d9a66a9d38d9b1b360d9b1b361ad8d981b4d8d9b0d9b1b3609aae71b30d99b343669b361b34d9b046ab66c6cd835b36360d5a9ab50d99a9ad26cd5a80
  decide +kernel

theorem part_lllrrrlrrrllrllrrl : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllrrrlrrrllrllrrll part_lllrrrlrrrllrllrrlr

theorem part_lllrrrlrrrllrllrrrl : start.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36398d9b1b360d69b361ad68369c6c6cd83a69b58d1b35a1b36398d9b1b3606cd68db0d9b0db1c7380da6cd86da1b68e1b36b436c706cd8d9b0d6c6cd835a6cd86d835b1b46d366cd8035a56cb64d89ad362d96c9b10dad1b1cc6cd8e61b3634d69b360dad1b4399b1b3607333998d6d1b1cc6b336b439c06cad694d69b1ad3620
  decide +kernel
