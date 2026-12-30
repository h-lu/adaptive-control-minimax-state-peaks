module

public import PeakReview.Proofs.MixM6.Part0002

/-! Mixed root 6, leaves 53250 through 70617 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrrrrrll : start.l.l.l.l.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d36c368db1b0d69b361ad91b35a360e71d3c86ce741ce8eb627678c43674ed20366cd8d9b069b69ad8346da366c6cd834e6b6366c1a1ce8d9b1b360d366b6366c1a3678c733b1e06ce58d69dc339072735b0d9b1b358340d69b0
  decide +kernel

theorem part_lllllrrrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9cc36c5ad88d9b1b361cb90d9ac74e3c9d078cec782ec71b3636c11b3636730da5b3c620ed61db21d6c4ec878ed0ed276c41d69d8b90ecb9d10ecf0d9a73609d9b3443ad61d66a1e66d8f04f638d9b1b6080d9cc6cd86cd636869b4db0d9b1b360d1d8f0e6c760da761b34e6c0d69d2ec46ba434d78c78cec781b396359d8b90686b638da4ec6d86d3683663a761b34e6c1cd686ba49ccdb1d83a71cd8db03999d8f0c6cec606cd40d4
  decide +kernel

theorem part_lllllrrrrrrrl : start.l.l.l.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrrrrrll part_lllllrrrrrrrlr

theorem part_lllllrrrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b61ad1b36360d9b1b361ce3a70dc74e80d9b1aec70d374e8686b369b986c0d9a366c6d8738d8d9b06cd8d9b0d9ce1b3606ce3b1a78d0d9b1dc34ec681ccd8d9a0
  decide +kernel

theorem part_lllllrrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrrrrl part_lllllrrrrrrrr

theorem part_lllllrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrrrl part_lllllrrrrrrr

theorem part_lllllrrrrr : start.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrrrl part_lllllrrrrrr

theorem part_lllllrrrr : start.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrrl part_lllllrrrrr

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrl part_lllllrrrr

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllrl : start.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1bacd86b60fa30f864d6a36c6d38e6361cd9a61ce369b60d9b1ad86cd8d6c1ad0db1b38da7086e334d6d1cb99d06d3d06e370359cb4d46cd86d35b0da6cc3696d26cb90d9b1ab501f0b99a6b4d686b356a1b36368d9ac733a0da5c9b4b90e99b4d61ad35a0365ce34db0d9a72d35a3569a3569a8072bb49363656d8d6c4d1aea036672ae567338cb968e96a741b59a8c6c78c9cbc7466d61b086c36a6f0f0bc784d96c9b62e4e718db1b45cb41b2d35a6b61b360d91ab64e5c9ca74d2d0d66cd9366c1c874e39726d5a1ad36c06b566d36358358d6b661a8ead4d66a01ccb9936a6ad586b56c26a7c9873533acd3501f3638b0dc0
  decide +kernel

theorem part_llllrrl : start.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae4da8d9dc1726cf60be11cb4e67236669c6c9b34e36371a70356b1ad9a43cb4e0d6ae5686d1397272d1ad8ce70d9b1c6c36cd867631b366c339c06b4d69b0e5a6cb64d68366c6b41e397272e46cd6d01ad365a6cb1b3334d99b035a68ead403e6c50
  decide +kernel

theorem part_llllrrrl : start.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d369dd0719ad35cd0e68f11ad998d6738e9358356e70cd1b3366c731b3074e836719ab3839ae84ec761b1ce3b0c79b0ceb61b0e5e360ec6b366c1a7334d99b0d1d8d8ec6c06cce719b31b34359ab4d68365b306b4d6669a9ad98d6b30d98e64e69a6cc0d569ad1c1d8d99ce31ad367303ab500
  decide +kernel

theorem part_llllrrrrll : start.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6e3a70d9b86cd86b0d9ce1b636c36c7435a0d7386cd9c1b39c367381cce70e71ce0d86d3730d9b1b3983671b3986cd8d9b06cd0372f661f01b38d98e5c9ac359a72e4d68366c6cd9b06ce6366d81b8b71365c86cd8d9ad0d9b1ce3a0d9b1735a26cb6403cf1c7381f2e606ce393969ac3b1a6e272d3968371cd86cd8d9b06d8b64db1721b36366c366b46cd836c5b26d8b901acd98d9a8dcc6acd58e65a9ab46ccd358e59a00
  decide +kernel

theorem part_llllrrrrlr : start.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce36c70d668e71b6386b6398c366d8db06cd9b41b370dc1b346cdb1b60d9b636c0d9ce1b370365b26cb40eb34e669ac1e39ce1b86e269b398d9b60d9d86ec0d980d9d8e3713a746e70dc06b54d9acd435a72b46cd9c3717272d01cb4d9ab540
  decide +kernel

theorem part_llllrrrrl : start.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llllrrrrll part_llllrrrrlr

theorem part_llllrrrrr : start.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce36b1b660ed740ee704e786d99a372cd81f47a07d0f83c0
  decide +kernel

theorem part_llllrrrr : start.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.r.r.r.r (by decide +kernel) part_llllrrrrl part_llllrrrrr

theorem part_llllrrr : start.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.r.r (by decide +kernel) part_llllrrrl part_llllrrrr

theorem part_llllrr : start.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.r (by decide +kernel) part_llllrrl part_llllrrr

theorem part_llllr : start.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r (by decide +kernel) part_llllrl part_llllrr

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrll : start.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34f1668d6a9f13671435a9c394db474c69ac6cd69b360d66b26ad9a43b1d3a836d473861cbb1366c7386a39b685b4dc31ab6698d5aa36a9b4369b4681ab5379941ab535ab423acba7459356cb21b174eca359ad1ab517389aa6cd399a356ab0ea74369b1a36651ab4e2d4b5a6d1a6a43ad53a0e5c90
  decide +kernel

theorem part_lllrlrlll : start.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4f1b383cc71ac76356cd1b43c73a0e669b06ccd34d99cc6b1a836cd3a71b0d5b33483b29ab5989e90f9c1d3d06f24734d9b1b1a8ed86b668d6c0da69ad31ce8e9839c6c9b36351b36364d6c60dc69b31a91f8635c8f9c73607c38d6b4e80f1b4da1d873347a369b0d9a6cd86b3583b61b668d6b036b46b61b663873a3981b8d8e639c635366c6a6d8d6a1ad3586b4ce98d8074ae968d669b1ad334d18d57a38b51b2ea6669b0ea80d695eb44bab5248d96ad34745ad93a26b1ab5358d696a352d669ad2d4d61b2d66135a575286ab543ab64c57e16e2399a78e7438e661b2b66d1a5aa0ecc3aa7524797251aab56b346b545cc9aa3caa0
  decide +kernel

theorem part_lllrlrllrll : start.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x78cce58d9b1a78c6cd8b90d9b466c9b2d1ad8d9b0cd9b18d9b45b20da6366c6cd86b363966b0723669b2d361b2d6685ab53a88d9b1a736346cd8ce6c46cd8d366c6c8d9b469b368d06cd8d9b0d369b618d9a6b45b4da2366c666cd634c6cd8b366c581ace64d6a1cccd639b1b27346e33439b19c9b2c6cd8cb714d95a835b326d41b368b71356366c59b29ccad43656a6b1b2cd535683a4d669ab346ab5468369b45ce26ad1b358d6a2d9b44d95a86d38b9934d69b15b3629aa16b34dc5a6a3956aa89ad932d46cd8d68b369b4536656ca366b166b4d62c6ccae650d9a56cca6a9aad4cc3939b15b29aa6cd2b54d546aab58723569a6ad351b45b320
  decide +kernel

theorem part_lllrlrllrlr : start.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1fb08f2e670d9a738d03f40de760ee81af1771b0f3806f611bb1c770e1e6e0f83b636b41e701da6d83b83c73870f86cda369b21dc6c1cda369b468e73203d3c5c8e579280e5ce1ce743c3b4da87606e8dc370e93cec369b43673836c641e3a1e57398e263a1ce71cec1b61d8d9b46b43b341e66cc3b360da6cd8d6876606cd5a68ecc365b2d13d47460e5d2734ba46aba0f1c734d6a68e8d693666cce4751cb935236c1d980
  decide +kernel

theorem part_lllrlrllrl : start.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lllrlrllrll part_lllrlrllrlr

theorem part_lllrlrllrrll : start.l.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b333533669b346cb3518d996d388d99a99aca3665692d9a6cd1b335619ab58d5ac2732d91ad34d968cd9a6b46ad463995cca1ab5362da9c4d68d666cd859b284d696a996cb5a63a235a6cd6199ab662c6acd46aad49a6cb34d58d48
  decide +kernel

theorem part_lllrlrllrrlrl : start.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4cd3366c6cc6366c6c699ad8d6c366c30e6696d3348d9a66b34c4d4e71cc69b36346cd8d9b0cd9b86873363366c68d9b1b346738da30733634d9b31a35a6b19ad35a235ad19a6b633506b34da0d69a9b46a66b34d68d68c6cd3335b1b11b33352d666c91acb525acd635a336c6b44da71732366c6c99b36331b38d98b9c643995cca6ad1ad8b53596a08
  decide +kernel

theorem part_lllrlrllrrlrr : start.l.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d8db1b61b36366c1ad0d9b1b361b34d9b066b3668d9b30d8366c6d86d8c66b636c36c6c346cd8d9b0d9b1b0cd9b1b361b36366c1a0d9b1b61b331a6cd8d9b0d9b1cd8346b366363366b1ad186ccd3671b30e4d99a6cd8d68683598e71b361b361b370d986d368ce711cd8d9b0d366cd868d9b46cda1a6d8d6c306cd35b0d9b1b360d356c6ad68635b1ad17388d9b1b8d869b363669b0d1acd8d5a3366c6ad441ad38366cd1ad19b4da2732d46cd8d9a35a3359b361ad98635a65b4e21b32e64d6359b266c85ce2d3635ac6b45b3626cb43569a6cad4d608
  decide +kernel

theorem part_lllrlrllrrlr : start.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lllrlrllrrlrl part_lllrlrllrrlrr

theorem part_lllrlrllrrl : start.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lllrlrllrrll part_lllrlrllrrlr

theorem part_lllrlrllrrrl : start.l.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73b351cec3a7981cd99a8f1ae6356c0799c8e9b33641cd9b1b23699ad308f74878e6b0ee83ce87703ce366c6c1b8d9d81dc366c6b3583c6d36b00eec1acd9b0d96cc1cdac6b660733a635c87339366b1b1b239cc6b4d9b0d9a6a0d6699ad31b5335a9803ba19ccd98dc74c359a8d9a6b346cb431e731c5e368d6cc6c371b4e0e59ac1d5a9039e668f33660f27986ccd9366c6d3503ad1ce66a0d6ccd1ab568472ecd0f50cd99a9b6361b334da6c686b3364d5a1b333666a365a6b06b4d4a0
  decide +kernel

theorem part_lllrlrllrrrr : start.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72e5d9b0f1d80f387c1b3c3b34d9cc03e5c1f41bc5d9b0f1e00dec3b0ecda1e703d3b0d69b079b6075a6cd86b4d83b58dad00eb6361d9b41e36639cc1ad99a6d8d6839a6d86b3369b007c5cc7c3b0f361e079c38e63b635b079b41e3670e6c00f8ce781f21cece3909cbd387c0ec71e71b383b3701cec3b334e71b3801aed8d8d91e9b61b363607366c6c6c8eb4d9b0d69b01dc6c6c8e6ce636907366c6a3669b34d08e7c6d60f83b5a36b41e6c0ed8d6c366c6c1e9d86d35b01f0d9b1b361b358da0eb366c35a6cd403c6cd9b0d66c1db1b3660736c35ac6b43b1b4da06d3ce0d9b1b26cda35a6839b1c9b6366d06b4cd9369b1c800
  decide +kernel

theorem part_lllrlrllrrr : start.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllrlrllrrrl part_lllrlrllrrrr

theorem part_lllrlrllrr : start.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrlrllrrl part_lllrlrllrrr

theorem part_lllrlrllr : start.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lllrlrllrl part_lllrlrllrr

theorem part_lllrlrll : start.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrlll part_lllrlrllr

theorem part_lllrlrlrl : start.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ea4aecb66c3aa1da9133574ac98d68
  decide +kernel

theorem part_lllrlrlrrl : start.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7f413f23e28ba435a6cd86cb6685b36a26b1b36366c366c6cb4d82d69b361b2d9a135b2745a86ad93a8ba992d666cb4d86cb56916cb64ea26a0
  decide +kernel

theorem part_lllrlrlrrrl : start.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b363719c9ad0d69b1d38b64d60b66c6cd86cd359b04d5b27517532366d86c7363986cd8b64735b0d9a6cd83670dd1b3586cd835ac6b5866d368c1b366365b30d36a6d4639c5b23666cd86ccd9c1b1b33668d99b360e61ad35a2da6d1069e34cd639b61b3878d8738b439c5c9ac6b6635b30d39b18e7168346ad3636717326b0d96ad342d96b346ad910d669ccb5361b2d6916cb59a356c89ac6ad98d6c8b6a744d5a3671b31b2d19b3366c365acd0c732e643996a69accd98b42e65a6c6b6635b22e744d5a1ab4b6a65cc9b04d6c9974a0
  decide +kernel

theorem part_lllrlrlrrrr : start.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e3e6359b340f83e85bbb07981f11db1d8f0f1c1ccd8f38761d380f4ec35a733600e9cb9878cbb36370d41e3a87a93a1cdb68787638738e70f1d35b039b3879c073670f3835a6c39ad3478da9b41b34d680ec7c2ec7073638e4f38dc39b0e5a03ccb6731cd1a8c7573240
  decide +kernel

theorem part_lllrlrlrrr : start.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllrlrlrrrl part_lllrlrlrrrr

theorem part_lllrlrlrr : start.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllrlrlrrl part_lllrlrlrrr

theorem part_lllrlrlr : start.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrlrl part_lllrlrlrr

theorem part_lllrlrl : start.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l (by decide +kernel) part_lllrlrll part_lllrlrlr

theorem part_lllrlrrlll : start.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd6b0b4d63578cd1b363c59ac176b0e475a8b0ea6d1e1c9b38a6cd3666b0e5a6a9d8f0f18d9c731a836b1b5a0ea6d51e0da9b46ce860
  decide +kernel

theorem part_lllrlrrllrll : start.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d9a6cd8356cd1b50ed9a1d4e0eb66c1c9e8c35a738e61ccd8da6c1acd8ea71d38359a6b6075a366c6ccd98366c6ce61b3366b01b668d9b1b30d99ce3986d0e6cd8d9b06b668ea0359b361d3b07539d06d68db0e6e06ad9a4da36a6d0d9b1b381cf0e70e9c3b13669d8f0ec781d9a39b340d9b1ce1b49ab9c730da6cd80d9b1ac5b349a9b34b969ad1356a1ab534daa6c03c69b1ac6d69b360d5b346b583d47383b66874c78c1b63b0ec78366c73872c3733473b341cdc1b5a36d436c1ab59a4d6a8da6d0da6c6ce00f45a6c753666c3a98eb66868e6687363c363964d96c6a7663686cf06ccd98d606cd3d169b0d57368f0e6399980d996cd26ad1ab664d6a1b53390
  decide +kernel

theorem part_lllrlrrllrlr : start.l.l.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b363c69b1ad0ec7878c7334c7370ec3b1e0d9b1b3873340d9a6cd86ad3c669ccc8356cd1b99475360da9b1b3618
  decide +kernel

theorem part_lllrlrrllrl : start.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrllrll part_lllrlrrllrlr

theorem part_lllrlrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x78cd366c761b8e0d66c7a8b93582d5e3346cd359b04ea6ad9a17a88d9ad1ada46cd86b5a3639b06cd8d9b0d725d8cec708d9b361ad90d9b1b361b32ec786e3846cd636b481d68d9b1b360cdab66c136b6685ea23b1c78e1cd8ec371b1d81acd63ab61789e8ce41a6d3978c366c6b35831ccd3ad1b1b86e38366c78b4e5a0e4f8cd1b34d9b0605d8f0f18db1b1b61cd8ec0f51726b1cd9b1b360bad684e6ad9a17a88275363c34d5a9b54761d8e0e5a6c7663669acd82db6684f51682d5d8a6cd3c5a6c10
  decide +kernel

theorem part_lllrlrrllr : start.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrl part_lllrlrrllrr

theorem part_lllrlrrll : start.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlll part_lllrlrrllr

theorem part_lllrlrrlrl : start.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd3b1c78c366c6cd8359b31ad9836b1b34d9b06b6636a0d6b1b36366c1d386d5ac343b1c763c1d8ec36c760733639c6cc1b3639935a6c6ce21b34e6730d9b1ccd8366c6cd89ad34d9b1078ce4db1e1d8e0d66b1cb4f160d9a6b50d6b1b34d9b06b536a03e26db1c1d8b98e6c78770c1ce9b41b34d9b0eca766c6c6a0da9ba06cccb66c693556b32356a9ad436a6d1b381e2e6c760ec71b8d8e6c0d9b1cd8766c3b0766c6cd86cd8d9b00f26ec61e2d8db1c7630399cc7638f1b186d9b1b361b363983db066cd8d9b0da6d1b3601b34d9b0ecb1e6c66c80d69ad19b363646b4d62d9b16a1accb66c6a35996b3341acb99a356ac35ac9b500
  decide +kernel

theorem part_lllrlrrlrrlll : start.l.l.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4da2da6d139c5b235a6b45ccd91ad368b65a8366c5b4d89b2d91b34b5a6c4d996cd20
  decide +kernel

theorem part_lllrlrrlrrllrll : start.l.l.l.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x766e0ee0ed86e368739836cda366c1d9b075b1d8cd8369ad86cda0eb686e3603d9b07d06b98d72369b4369b46cd81cbc6b636730769ad80d99b4c6cb691ad35a1ad2d66b18d65b3588d6c9ad900
  decide +kernel

theorem part_lllrlrrlrrllrlr : start.l.l.l.r.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f4366c6cd86cd6366b036cd68da6b40dccd8ec786c1b36366c359a6b3581da73360d69b361ab5a03d8e1b36366c366c6c1dd0d6c6cd86b6366c0798f3c0e69b61ce1cec0d9ac6ce61acd6360f4763c3639b1d876381b36366c366c6cd8035b67383b6366c06ccd98cd66cce706366c66d23666b6631accd6b18366973398d631b32d646ad9a6356b481bc3a787389f383a7474e80d9acd866d2729b62d6cc636c5c86ccd9b0d99ce0cd7344d6539c6c6cc5cb4e67231ab4b5a900
  decide +kernel

theorem part_lllrlrrlrrllrl : start.l.l.l.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllrlrrlrrllrll part_lllrlrrlrrllrlr

theorem part_lllrlrrlrrllrr : start.l.l.l.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e35b1b60e6d8db0366c6cd878f06d8d6c39c0d9b386cdb1b606cd8d8f1c366c6cd873c03b36366c399cc72d1ad8d681d9a6cd86b4d4d69ad00dd3b07706d8db0dc36c6c1bb1d0f3836c6d87386d36c3701d9b1b361b35a366c0ecd8d9b0da6b46cda00
  decide +kernel

theorem part_lllrlrrlrrllr : start.l.l.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrlrrllrl part_lllrlrrlrrllrr

theorem part_lllrlrrlrrll : start.l.l.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlrrlll part_lllrlrrlrrllr
