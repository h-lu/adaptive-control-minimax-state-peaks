module

public import PeakReview.Proofs.MixM4.Part0074

/-! Mixed root 4, leaves 1473339 through 1493127 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrllrrlrlrlr : start.l.r.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ae4e568d69ad0e5a5ad8b49ad35682d66b46d61ad35a359ad04da5a5ad8b49ab4d95a86cd8b9366b16d23365a5ad8b485ad3568d66b435972d26b4d5a08d66b46d1ad35a35ac17336b1c26b4d5a359b43569b2b51ad35682d6b1b1acd68dac10da5ad86b62e46d335d06cd62da4d6c59ad62365a6b62e41b361ccda63a366c6d1b4b5b074cd70391b362da4d66cb619ad88d96d1ad8b435b1749b35b0bb311b68d86cd633693666cb466b620d9b1b0d6c71cb686ba61ad8b4d9ac5b235d1b2d06cd81b8d86b4d5a35a6b435a6d2d16cb590b59ad1b586b4d68d66b4139696b62e49ab4e5686b58b9366b46d12d69b4b446b4d68d66b0d66b16b4d6810e4
  decide +kernel

theorem part_lrrllrrlrlrl : start.l.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrllrrlrlrll part_lrrllrrlrlrlr

theorem part_lrrllrrlrlrr : start.l.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b35a36c35a6b46b35a0b699acd68d84d69ab46b35a1acb96935a6b416b358d8d69ad1b3582366d316b626d638d66b46d0b66cc4359ad16b4d686b4d968b66b116b4d68d66b0d66b16cb6426b4da5a366b8365c9b4ada91ad3696834b65ac9ad35a1ad3968b66b111b358e365b26b42d99b358d84d69ad1b3586cd62d96c85b358d8d69ad1b6082d9b316cd61b335ac6c2d9ad06b63a3696d06b358d8d69ad1acd60b666b358d84d66b46b586cb64d66b416ccd66b1b4235b25b3586ccd6b18b5b104
  decide +kernel

theorem part_lrrllrrlrlr : start.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrllrrlrlrl part_lrrllrrlrlrr

theorem part_lrrllrrlrl : start.l.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrllrrlrll part_lrrllrrlrlr

theorem part_lrrllrrlrrl : start.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab4d95a8d5ab4356a6b4ad46b356836a66b3568e0d9b15b29b4e36b1c2b66c51b2b5366c56b4a1b398b5a4b5ac6d1ad936b05b398935a56a6ce62b5b141ab3568d5ab43569b4ad46b35680
  decide +kernel

theorem part_lrrllrrlrrr : start.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3662b694da66cd63615b3628da56a6cd8ad9436c66ad93685b36626b35a36c366c5ab642d99ad4d845ad8b692e66d316b62436969cad1acd5a1b4b68b5b16b6136969cad0359ad1b586b4d68d66b05ccda709ad35a359ad0d65ac9ad35682da9b1acd636a116ccdb1c2b66c5359ad1b586b35a35ac15ccd98a1ad3568d66b4359ac5b2d90b5ac6c6b35a35ac135972d26b4d5a1b4b4dac5a2d66cb445acd68d6b0d96b26b35a08b5ac6c6b35a36b05b36626b4d68d66b4365ac9acd682da9c6b58da111ad8ad4d9cc56a3569b4ad4366cc5d25b335a9b42d6c49b4b4b66c5a40
  decide +kernel

theorem part_lrrllrrlrr : start.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrllrrlrrl part_lrrllrrlrrr

theorem part_lrrllrrlr : start.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrllrrlrl part_lrrllrrlrr

theorem part_lrrllrrl : start.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrllrrll part_lrrllrrlr

theorem part_lrrllrrr : start.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4da5a35a3595ad26c359ac66ad23695b49ad8ad6c46b4d5a1ad8b66b0b66d316b624d5a6d2b506b4e5a36a369726b62e91acd680d6b46a6cb49ad643666b496b5926cd68d8d96c9b3582d99b358d846b6935c86cd8cd92d9b1b31ad8d84cd9696ca5b362d6366c5b22365a5b216cb535a3666b4d86cd98371b0d65b296b4cd9b16b09ab5359ad2d06b426ad2b50d6b269b3359ac6c35b06ac6b2d35b1748d968d96a6ccd9686b4d6b216c8d5a9a6e8b534360
  decide +kernel

theorem part_lrrllrr : start.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.l.r.r (by decide +kernel) part_lrrllrrl part_lrrllrrr

theorem part_lrrllr : start.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.r (by decide +kernel) part_lrrllrl part_lrrllrr

theorem part_lrrll : start.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l (by decide +kernel) part_lrrlll part_lrrllr

theorem part_lrrlrll : start.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d59b4e3354535acd4b6c66a4d8ea4da568d99a9cb54669ab52928
  decide +kernel

theorem part_lrrlrlrlll : start.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae4e3394d6b526ba474e1ce30b6972b7189ae651c9ad68e8e46b52dc66cc635a99b370cd9b86c30d6c9ab50d6c9ad6874e818da999ca5ab52d9b1ce1c9a35aa3935aa74688
  decide +kernel

theorem part_lrrlrlrllrl : start.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad4d56cce6235a8da936d1c68d9b34746cb5c35731cb60e5ba306b68da71ca6d8b5a365c81b33666cb4635d341b56a39ab50db1d40d6e30d699a9ad2d72395c86b4b94d9726b1ad8b5a06cb361ab4b6672689b370e3691ad8d8d9c6d0e6c63666d386cd873638d9c1b370d8366c67336367069b63368dc636c66e31b33435a60e5a6c6b931ccd4d68d9c5ad06cb5a4d969b1ab935a0399a6b1b36370e7186b91ae6366c3671b0d9b46d86ce61ad3a371c0d9736307339358d4d9ac5ad8e1a835a72d1ad35a1ad365b2356a06b660
  decide +kernel

theorem part_lrrlrlrllrrlll : start.l.r.r.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b38
  decide +kernel

theorem part_lrrlrlrllrrllrl : start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb69b1356cd88d9c5b3626cb66c4356cd8a6b651ab66c4d5b3620
  decide +kernel

theorem part_lrrlrlrllrrllrrl : start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d35a36c336a6d46ae4d5ab074e369b07239b1b1b4d8674e3a70d6a71ae538366c6e360d90d69ae46cd1a6b4d5b0da6b60da6d1b3683646e39d0dc35b1b0e4d5c9c6cad71386cdb0e5c9b60738e70e9c6d4e06e380
  decide +kernel

theorem part_lrrlrlrllrrllrrr : start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38d5c9c3671b38399cc6ccda60dc6c35b31cb361ad3666cc1ab9a3656cb0d6c72b60736360e56b89ad9b11cb35ad88738da9ae507339c367306d8d86d8b4db0d9b16d89b43a59b61b62e636c0d996ce271b32d9c4e1ad8b9368d9b16b62740d9b1b80da6b51b3687336636730736361b38d96b60dcc35a6ccd986d8d68366d1b81b3a58d9b3660d9ad646cd839c738738e703674e86e0d99b31b363366c706b63a366c674c1cb36c36c5c9b60d99b31b36366c36c06d35a35a6b4366e00
  decide +kernel

theorem part_lrrlrlrllrrllrr : start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lrrlrlrllrrllrrl part_lrrlrlrllrrllrrr

theorem part_lrrlrlrllrrllr : start.l.r.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrlrlrllrrllrl part_lrrlrlrllrrllrr

theorem part_lrrlrlrllrrll : start.l.r.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrlrlrllrrlll part_lrrlrlrllrrllr

theorem part_lrrlrlrllrrlr : start.l.r.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce3636634d9a6cd86cd868d6c6c6ce1c9b370e70d9b1b0d98399b1b31a6cd39b0e69cd0d91b370e70d9b0d98dac6d86cd86ce6361b380d9a65b3626ce34b66c7261aab71a4d9a696cd8d98d035b326d46b664d6cc86d4e8ea740d98
  decide +kernel

theorem part_lrrlrlrllrrl : start.l.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrlrlrllrrll part_lrrlrlrllrrlr

theorem part_lrrlrlrllrrr : start.l.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x732b9c71c9366c699ad39a366c3435a99cb3666b0c3a5ad26d436a6d46d86d8c34d9b1b1b2e1a9b39c335b1b0d986d61ad366366d0e66d31cb643670d6d1ad1b369b06b4d5a369ad0736360d9b3606cb934db1b1b2d872365c99b363635a6c34366b81acb5c9b0cd5a9b1c9ad38d670e71b06366b60d665ad38d2741a8
  decide +kernel

theorem part_lrrlrlrllrr : start.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrlrlrllrrl part_lrrlrlrllrrr

theorem part_lrrlrlrllr : start.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrlrlrllrl part_lrrlrlrllrr

theorem part_lrrlrlrll : start.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrlrlrlll part_lrrlrlrllr

theorem part_lrrlrlrlr : start.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb9f04d6db237430f4f237a82d9cd68733ad1ad06c1e99ad9c3c866e4e5b30e66cd8d83ae47338e67306b98e5ba19b4da3746e803a71ae6636d8c00dc39cbad618ce937668c6cc7630ed61ad86e98db169d8e3a701ad86d66b1d09d9b1b38366c35b3639b1b06d8e8e9c39c6e03746d1ce8e5cc72e700e67334d69b1ad3a0d9b34d607963ccd0dac01d69d3a2dc40
  decide +kernel

theorem part_lrrlrlrl : start.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrlrlrll part_lrrlrlrlr

theorem part_lrrlrlrr : start.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e9ad45e28e69a66a9ad4d56cd235d235a639c71a26b3359733631d9c6cc686b66635acd39076533a7503665d3a39c366c3641ab9936c666b363b0d98356a74b2e9d1c90753a35ad235d40
  decide +kernel

theorem part_lrrlrlr : start.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.r.l.r (by decide +kernel) part_lrrlrlrl part_lrrlrlrr

theorem part_lrrlrl : start.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.r.l (by decide +kernel) part_lrrlrll part_lrrlrlr

theorem part_lrrlrrlll : start.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad6935b22d68d695366c6cc5d2e4d68e65ad09ab64b5a6b1ad3611acd65b26cb435b2d35606b34d99b31a2d969ad36365b04e596b21ad35a35a70365729a6b4a6b4d66c6b360ad9b33598535ab496d8a35a6b4d8d5b06cd96a856b2b55039b1a56cca6ab546a6aad54d56a8d0
  decide +kernel

theorem part_lrrlrrllrll : start.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d4e3a656ca336731d85d8b68e5c9b0e5c762e825ad8cae71b31cce9c146d38b669365ac8d9b1b31ce4b5a35a6c12e669b3456acd9b1b30a1ad66b1ad84b5b36324ece2d711aba4d686b365a15e568d9b0d9ab0a0
  decide +kernel

theorem part_lrrlrrllrlrll : start.l.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad4ce5a74ce61ad35a12d5ad3970d66b09365d93b2362e7646c49ad35a336c5b2d91acb642d69a99b362d968dc5b2126cd8bb265d93245b7646c5ba36235a59b2d353716b05ab2d5ab10d69d4cb6428
  decide +kernel

theorem part_lrrlrrllrlrlrl : start.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad972d1d684d6b4d4eb422d699c5acd3969ac25acb5ab1239716b4d63ac2d699c48d96c9b2d1ce2d96c86d8b664d96d885acd3996b0d5a6cb5096b3365a6b0d5a6cb582daa5b5226cb9723b23596d89cb4b590b5a72d1d686d8b664d96d884b65b26cb4738b65b21b62d968d96d885acd3969ac3569b2d9090b5aba26e45cb935989ccb5596c91ad58d6ac2e5c8b9726c4d96a7646cb5365b216ba356ad096b5635ab0ba5c884
  decide +kernel

theorem part_lrrlrrllrlrlrr : start.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae2f29d44d65ac8eb19acb5c4d96b2172d97389b2d9096b4e5c8d5ad0db16cb646b2db10b5a72d1d686cd8b65a3716cd8849b56c9c33d312d6b2d71356b216b65ce26d9090b65d389b2d91ad97326d90b6ad3a84d669d61acd365ac16b8b5ab10ea5c9b65cc9d90bad4e8424
  decide +kernel

theorem part_lrrlrrllrlrlr : start.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrlrrllrlrlrl part_lrrlrrllrlrlrr

theorem part_lrrlrrllrlrl : start.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrlrrllrlrll part_lrrlrrllrlrlr

theorem part_lrrlrrllrlrr : start.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b698ba936ad49975932364
  decide +kernel

theorem part_lrrlrrllrlr : start.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrlrrllrlrl part_lrrlrrllrlrr

theorem part_lrrlrrllrl : start.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrlrrllrll part_lrrlrrllrlr

theorem part_lrrlrrllrr : start.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad36695b28e968da5ca68d5aad46c6ad236c761b63a15d3398a6b2d3a71d385b362365a73362d9b10d56a6cd8b66926b366c5b3482d66cd8b51b3665a1b36568d9b2d049d3a398ad9b14d5a73a362d9b11ab4eb1d686e16e8d886b366c56cca359b362d9c415b366c5cc8d9b362d9c4366ab51ae65a8287638ec62d9b12d5a6cd8b649acd9a5b21ab4d9b16c9366cb485b365a35ac366ad1b5824d9a56cd29b3665a8d6cb50d6ad27582dac758763b0486cd8ad9a535ab1ad61ad636c15d3a3a7428d9b15b329ad5a35ccb50ec7560aec75874e850d9b15ad29b63b0db1d82ba71d3146cad4ec761d315b36280
  decide +kernel

theorem part_lrrlrrllr : start.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrlrrllrl part_lrrlrrllrr

theorem part_lrrlrrll : start.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrlrrlll part_lrrlrrllr

theorem part_lrrlrrlrl : start.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x78ccd9b331ad98730da996b535728d7035ac9ad5a86c7526b4b1b32e5a6b13596b1b2d1d2e4d68d99ad08d59ab68d61ace5a6b46cb40d99acd668c6d64396c9ae46b4da03b19a666d3631cb2e999335a4e50
  decide +kernel

theorem part_lrrlrrlrrllll : start.l.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acb59353b31d87176633b63189ccad4365ad1a74ba4bd8c67a4c4d696b4836356a5ce34ce761b86c26b36668d2732d16ad2e9da1b86764ead0dc24da6c66d93636c16b4d6c8cd96c9b2d91ae2da093a6731732ec6488
  decide +kernel

theorem part_lrrlrrlrrlllrll : start.l.r.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d62e5c9b2d91b2d682e95cb4d97235ad08b9726b51d685b2d9365b239726cb6425cb9358ea2d96c9ad1cb9365a123a6725acd68ed0ad66b475a14365b26cb6472b9365b21cb4b5b23745c96b216cb64d973239726cb6436c5b2d91acb5b2096cb64d968d96c9b2d90d6c9b2e46cb5b20b65a6b1b2d9365a1b2d358d6c9b2d049ab4e5c8d6b436b45e25ad2792e92f1690b5a72e475a1cb4b5b23a5c96b6212d96c9b2d6991cb936c86b2d96c8d65b6416cb64da65b239726cb590d6c9b2d91b2d96c8242
  decide +kernel

theorem part_lrrlrrlrrlllrlr : start.l.r.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d8b5c9b646d360cbac5cb9365b235a6b414d9b1d85b36366c25cb935ac8ed0b65b26cb66472e4db2123d267931738ce2b99b1d850d6c9b646d361abb14da35b05b2d9365b3632395b26cb643d15a9ab646d68bd12d5a825b36366c369b1b360ad96c9ad686cb64db21ad9365b235a6d9051b3636636c6c335a6e46cd878adb235612d99b1b33616cd8d9b0da6c6d8242
  decide +kernel

theorem part_lrrlrrlrrlllrl : start.l.r.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrlrrlrrlllrll part_lrrlrrlrrlllrlr

theorem part_lrrlrrlrrlllrr : start.l.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x798ba4bad35a3865b66b4648d6972d235a72e46cb5a1d98cec62db3361d175a70e88e96974c871ad3968d66b43a67317698e2db246b4b99b10e172e4d96c8da6e435b34696b666cd0d26ad6c91d3a2dca0d39726cb591ad39721ad56d3432db514d7496c8ed319d316d6a2b5d241c89b33569ac35b2d5c8d968362d9b19cb6361c6d68cd9b1732da91ada838436a5d26eb464bd6291acb9721ad35a36b0e66974cb691ad2d9c438d6b466ae4d96c8d972e418b9726b2d6ce21ad39721ba2b64d96c8e95b49b92d9069cb4ece17990d69ad0d96c9b2d9b191b4b64d96c824d6cb64d5b219b65ad1b4316d6335726d2e46cb56838e972e4e5c8d96b41882
  decide +kernel

theorem part_lrrlrrlrrlllr : start.l.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrlrrlrrlllrl part_lrrlrrlrrlllrr

theorem part_lrrlrrlrrlll : start.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrlrrlrrllll part_lrrlrrlrrlllr

theorem part_lrrlrrlrrllr : start.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad65ad26a2db2d93135a5aad5196cb56a4c8d5a4
  decide +kernel

theorem part_lrrlrrlrrll : start.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrlrrlrrlll part_lrrlrrlrrllr

theorem part_lrrlrrlrrlr : start.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b56d1a35ad2d5a350e366c65ab52d6a8c8d694dd326c6d874d6cc2da3586d6632ecc64eb196b66c648e56d43666c6cd8d86b9b1c1b4dc366c36c9b1b360d7363816cad9a36668b6c6cd86cc6cd8d9b06ccf0d846b668d6cd8370b5b347661071b36366366c6d83a9972b666c49b956b491ba64d86d632d9b1b1b363661936cadc68a3a9b25b026cd366c369b1a6cb6360dc3666c6cd8d8d860
  decide +kernel

theorem part_lrrlrrlrrl : start.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrlrrlrrll part_lrrlrrlrrlr

theorem part_lrrlrrlrrrlll : start.l.r.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab5356a356a6ce2b6714369ad46d356a0
  decide +kernel

theorem part_lrrlrrlrrrllrl : start.l.r.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b5a4db235c9d0db27586d9383666b45d38d8dc9c74e0d86cb539c6c7336186d2dac98d96ccd9a21c9acb53b1c74c5b36235a6cd8b66c4365a7336366c31b36696b20d0e9c6c6cd1ab4b66c5b3624d69b362b66c50d96b2d649b356a435a6cd8ad9946b36656ca1b2d96a4d6ab500
  decide +kernel

theorem part_lrrlrrlrrrllrrl : start.l.r.r.l.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b56c8ead43ad1d83ac751d30d9b15b3629acd68d66b436b46d683670b5ad1b5cc86d68eb41cc46cd8ad9b14d69ad1ad35b8d886d68dad06cd85ad6ce235b362d9b10eb475a8367086b2b653ad1d874e1a763a398d13656a9d8ec39c392e9d1b1a41b32b66c4eb47568758ea1a5ce8d8c8d9b16ce27996a3b38b643ac7568398b6b26d5a473a84355b2733632d9b146ccb539c6c65b36280
  decide +kernel

theorem part_lrrlrrlrrrllrrr : start.l.r.r.l.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a56ca359aad435a6cb526d5a0d6ad91b5686b568eb03ac71d386733625ad365a4d69ab4365b2d26b4d6436635a6ad1acd686b364d6b41cc273362b66c535a6ad1acd686b364d6b41b31acd68d6b436b46d68398473362d9b12e5b26b646b536c86b5a36b436c9d606b61366c5b3496d936b436c9d834dad1d61d4e1a21b362b594d6b46d686d936b419d4e8e9c24d9a56ca6d68eb43ac75832e9c731436696c96d93ac36c9d0ce673126cad4e9c7319b36240
  decide +kernel

theorem part_lrrlrrlrrrllrr : start.l.r.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrlrrlrrrllrrl part_lrrlrrlrrrllrrr

theorem part_lrrlrrlrrrllr : start.l.r.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrlrrlrrrllrl part_lrrlrrlrrrllrr

theorem part_lrrlrrlrrrll : start.l.r.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrlrrlrrrlll part_lrrlrrlrrrllr

theorem part_lrrlrrlrrrlrl : start.l.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab54e656cca355cca6ce2b71b143a6d46b4d572a0
  decide +kernel

theorem part_lrrlrrlrrrlrr : start.l.r.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d356a8da6b54369b6835a6ccad651acd95aa1b4d5aa36ad40d66cd1c5ad3671cc35b309ad9a693969b3846ad535c8738d8d2f1d1ce1a4d9b46cd86cdb06ce1ad356a35a9ad0da6b46cd68366c13c71b1a5ccd8c9b36366c39b1b60d9b0b5a9ad1b35a1b368d6d06cd843665b363173c3636c6d873835b309b32b6694f1c6c726d8db0f1e0d9840d9b46d86d8ec1b55b23ab60eb47606d936b5a2366d0d9b1b360e66c696cd8c9b363636c70d9b0b66d1acda1b636c1b3611ab2e71b1365c9b8d16b363738d8e66c0db1c3786c21ab594e5697638ec63988daa6b99a724035b936d0e706d936cc5c9e36346ce06cd3b19b0d9b361b386d35aa8d9b4369b3600
  decide +kernel

theorem part_lrrlrrlrrrlr : start.l.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrlrrlrrrlrl part_lrrlrrlrrrlrr

theorem part_lrrlrrlrrrl : start.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrlrrlrrrll part_lrrlrrlrrrlr

theorem part_lrrlrrlrrrr : start.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ad4b99b16d938e984dac6d613a6b5172355aa74ce62b66c51b62e91ad64db22d60
  decide +kernel

theorem part_lrrlrrlrrr : start.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrlrrlrrrl part_lrrlrrlrrrr

theorem part_lrrlrrlrr : start.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrlrrlrrl part_lrrlrrlrrr

theorem part_lrrlrrlr : start.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrlrrlrl part_lrrlrrlrr

theorem part_lrrlrrl : start.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l (by decide +kernel) part_lrrlrrll part_lrrlrrlr

theorem part_lrrlrrrlllllll : start.l.r.r.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b35a36c35a6ad1b3683699b58e0e56a6b62b651acd95a86cad4d9b16c93566cad41ad3568d6c35a6ad1acda0399d31ad1b358db0d9ab1ad83a66d8c0d69cad46b35a1acd968b5a6ad06b35a368d96c9ad606d2d366b16d23670d5a6b4b48d66c6cd6366b07319acd6c5c8d83569b2b51ad35686b4d6a5c8b5a6ad01b6336b18d9b0da6ad1b361ad359366b06b638d66b46d00d66d3639c0d9b0
  decide +kernel

theorem part_lrrlrrrllllllr : start.l.r.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d356c8d9ad0d9ad46cda0d36672d1ad86cd5a366b068d9ac6cd8b66b06ad9b1b3606b6365ac8d9ab6606d36a369ad0e71ce06ce1b362d93666ce19b3630d969b362d90d9966b49b362d366c586cb4d9b19ad20d98359ac9b587362db21b58cdac706cb4d9ac66cd88d66b4b64356a6cb58e1b365b20d366cb46b586b36968d9ac183719cd8733469b35a366c366d1cd83647358db0db46e0d9ce1b0d98d9b2d986d9c1b3568dad06d368d9b439c7381b381b8e398b6c66e384dad19b3646e339869acd968d9ac369ab51b358340d96c96cb649ab5356ca1ad935b22d696b920
  decide +kernel

theorem part_lrrlrrrllllll : start.l.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrlrrrlllllll part_lrrlrrrllllllr

theorem part_lrrlrrrlllllr : start.l.r.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b8ce6399b8c369b47361b4dc1acda36c35a6b46d80cd5b3636706b65b218d56b8d626b4cd39b16b46e2d906d872cd9688d36725ad26d8e366c70b99b4c46b5a4d6c86cb94d5b2731b2b64365a73363665b03636596a18
  decide +kernel

theorem part_lrrlrrrlllll : start.l.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrlrrrllllll part_lrrlrrrlllllr

theorem part_lrrlrrrllllrlll : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrlrrrllllrllrl : start.l.r.r.l.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e36366c35c9ad1ad35a0
  decide +kernel
