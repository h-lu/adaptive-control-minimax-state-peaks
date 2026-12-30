module

public import PeakReview.Proofs.MixZ10.Part0021

/-! Mixed root zero, proposed leaf ranks 9652998 through 9674465. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllllllrrrrrrrrrrrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1f1e853d33c98ece1b670771b0dcda380f33c980fa8f429f89d1e938769b86d8396b4d9ce0db40ecd371b8366cdc072d69d38d9b06d6807c9c7b13a00fb1b9c6c1d9b0d99cd8dc369b8078dad83d1b365b301d8f23b386dc7039b587535ccd801f71b1b8d8366c6e39b60dc73b0366c6e39d00ee370e70f1e1cf01b36370ec6d9c1b9c36ce0736b4371b5b01d38ec790e6d61b636cd800f91ad8e716cdc3701f388d96cd874db0b9b61b8dad81ce803b363c1cb66b61c1e7873c1dc0e5ad39c74f20eb40794d5cdc36c3a703cf0a72b9d86d8db381b8e6d81ae98d9b8000
  decide +kernel

theorem part_llllllllllrrrrrrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c7b07387c3d9b02371cf0726d9b0d99ad35a0dcd8d9b06ce35b1b3980dd1b3356b606f2366c733399b4036cd86da706d9c6e0d6b98db01d9b0d6cd8e6c0f38e706ce369b3706b4e6e000fb60f7039c3d9b07b3811ce3c78364e6cd8d9b06ce35cc6b6606d6c6b60e71b63681b36c8dc6e1b333666b90366e711b636c36666cce5c806d9b86d8396b6636c0db636872da7603ce370dc6e06e3635c9ce39b06ce70e71cd8079c7386e36371b80db1b61ad3c6c78d839c6c76368d9b0003cf0af31e9c17a366cb9c0f46cd8e717370dc03b1e601f47a15dc9d0ed93a0bdc4733639d19b8e6c39c07ce2366e1b8dc1b636c33c6d1b8da1d36c01e9c3e4e800
  decide +kernel

theorem part_llllllllllrrrrrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrrrrrrl part_llllllllllrrrrrrrrrrrrrrr

theorem part_llllllllllrrrrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrrrrrl part_llllllllllrrrrrrrrrrrrrr

theorem part_llllllllllrrrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrrrrl part_llllllllllrrrrrrrrrrrrr

theorem part_llllllllllrrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrrrl part_llllllllllrrrrrrrrrrrr

theorem part_llllllllllrrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrrl part_llllllllllrrrrrrrrrrr

theorem part_llllllllllrrrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrrrrrrrrl part_llllllllllrrrrrrrrrr

theorem part_lllllllllrll : start.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d4d69ad0db0f1c2e6d47864d69b15ad38a356a9ab51b35a333535b199a86cd869cab39598e6b456ca6b46b62b6536836274cd996a4d4b565cad4c9435729a8
  decide +kernel

theorem part_lllllllllrlr : start.l.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74b3b258d5a8e56b6a71b5a382d1ab946b4d68e596cb26b950d9b0723a9d46e136d8c5a6ad68d59ab50cd35ab1686ab5a4e5a5ae49ab4d68d9b1ad02eae5a4d5a9ad35a04d5a9d435a5acc6b4b598d9a6b46e38d99b301b51aad4d696c9ad35a399b33603686ad94d5b283674e1b361c9ce26cd68d8cdb1c46b936c2d366c719b63886acd8d66cc72d35a0d9b1b34d698369366b586cd6a1b235a6cd35a61b3586c9ad366b0db0e43975a26b4d666871ad5366c31b3598da3359b31b4603673072b717389365a6d362da6c488d9ad2ce5b5a309a8
  decide +kernel

theorem part_lllllllllrl : start.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lllllllllrll part_lllllllllrlr

theorem part_lllllllllrrlllll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad693aa335a74639668
  decide +kernel

theorem part_lllllllllrrllllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b35c8e336ab549b51b1a3656ca3aa5e93874a6ea496ce62d679748c6355b3988f4ac5d549ad0d96a6a3d2597572974ba48bb5131e547598e8d35a374336957338d1c7595649a9a6aad564cd863656b3a56a21b56835a1b569b10
  decide +kernel

theorem part_lllllllllrrllllrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d4b38ccd9a5b3626c66b5a4b1b652ba518
  decide +kernel

theorem part_lllllllllrrllllrlrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad2b94d695d28
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4adb331d44e8e93a966b69c4f28c6e945ad38b5c9e44e5753a88f4366726b9172a6ad4ea2e65a91d50da996b4d6d4a2391caea56ad2d1c46ae0e56ad528
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x752ee33470f54c3394ed98e87a466a6d99b31ad0db336635a0ed27690d986ab999a1b5a3a8e4d5b361d986b366c36cc0d752e60d66ba46c366c6cd86ccd986b366c36b06cd8d9b0d99b30d9b1b8d86ce366c06d68ea393669b361ab586b4d9b0d5b3406d2da4da5cb923966b4b6a700d5cba466a6b92e935c96cb64da0db4ba90d9b01aeae85d263a35b31d1ab71b0db341b5b4e1d9072ecd1c35d4c1f24cd1b363670d99b3836c6c6ce1b8d8d9c0db4e3643569b346ad9a1ccd8d66c399a6ccd81b59a6cc0d572a66ab65c9b4381ea4e3335c96ccd935a1b65b261d2d5b31d436ad98e81d80752d5b722d91e50e96ad6ad4e1e19d28ee8b01d4b97493ad23d27a40d5d4b56ce24eb66c48de430
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllllllrrllllrlrlrlrlll part_lllllllllrrllllrlrlrlrllr

theorem part_lllllllllrrllllrlrlrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75a38e4ea66e668ea0ce5791399c9b4cd986b4e6686b4e67236a1add4e0cd98dce1b59b26b41ba1b30d969ce3360da71b31adad1d468da35b4b47072d3729c72072bad19b521ab64e36a4d5b26d1ab648dca0d5a6d638d356b1d1b94e0e30e56b6992e470
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllllllrrllllrlrlrlrll part_lllllllllrrllllrlrlrlrlr

theorem part_lllllllllrrllllrlrlrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1af2633ae925b33674e33a5a1d835ad8e075e62740d7a48e5b386b91ad26b46ceb274368d9d3a87360d696cd8d83673393972369c399cc72e472e4d681d86ce5c9ad1cb93587339397239726b40ec1b35b0f0d9b361d036ba49c6bc99cb93c8743a35ce34e5c8e59cb4368743cc67598c06b3c96a7035e92674acec9762ec49d7490c3ad32d74945f45d495ad289ad0
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce3670e6730e5c9ad0e5cc791cb935a0d99a6ce36706ad99b06ccd9b0d9b306cb366cf486d0dacc3666cda8db06b671c0359b64b5a63a5b483671b387339872e4d686ce3670d99cc39726a1b3636c366e86d8366c6c6d8d839c6e1b368db07338e71c0d9e4eb21cd86ce9d0db06cd8d8e6c6c1b35b4e8c36c366d32e5c9ac730760d9b471b35b0e01ab5365b271cb49b2d938d69035c9d19cb1d4cda63a5e4e06cd872e4d68ce5c9ad18d96cc6b46b3663686ccd98d68f17626b40d6c0d6e519e56b4c8c6b90
  decide +kernel

theorem part_lllllllllrrllllrlrlrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lllllllllrrllllrlrlrlrrl part_lllllllllrrllllrlrlrlrrr

theorem part_lllllllllrrllllrlrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllllllrrllllrlrlrlrl part_lllllllllrrllllrlrlrlrr

theorem part_lllllllllrrllllrlrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lllllllllrrllllrlrlrll part_lllllllllrrllllrlrlrlr

theorem part_lllllllllrrllllrlrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1accd3731d1d386e91cba635d21b390d5b33350d9b8c6b4356cf270c746bac63683a97272ea983a5668
  decide +kernel

theorem part_lllllllllrrllllrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllllllrrllllrlrlrl part_lllllllllrrllllrlrlrr

theorem part_lllllllllrrllllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllllllrrllllrlrll part_lllllllllrrllllrlrlr

theorem part_lllllllllrrllllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d792e49c3c8e4cea96e5b38790f48dab6c6c3a87a43972396ce3670e5c86e5b386e41ad8e36c6c6d8d86ccd9835b4cd9b0d6cc074e8ed27a40e9725d93a3ad27a43606b57933e4931d07959d66cd1b43ad9a3a0ce711b560ef25487b24cf490d5ec933930
  decide +kernel

theorem part_lllllllllrrllllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllllllrrllllrlrl part_lllllllllrrllllrlrr

theorem part_lllllllllrrllllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllllllrrllllrll part_lllllllllrrllllrlr

theorem part_lllllllllrrllllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a336c4d5aa6c7a4e86d33698366c35c9cba46e86b31aad4d8ec5ad26b5a4359ad06cd835a719a9b31b31ae4d68e98da6635c9ae4366c0d74ad19ae969ad168c6b4cead10
  decide +kernel

theorem part_lllllllllrrllllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd63366b18d9b19b358c3a5d89ae90e976274b5b11ad3683656ca6ad46ce339b18d5cb06ab6533a5ad89ad0366730d9b1c6ce386cd8cd9b1b06b6335c70d6c66b6306b62d6c4d6c5b3630e97626bb1072d399356a36731d1b3670db06ce4cd9ce1d03665b389aad51b363366d870d9c5b38c06ccd8d6d387036696cd8c6ab651ad3686b54ce91b6a4e1ac9acd8cd9c6c3656ccc35c5ae31ad660d696cd26ab546ba4d6835ab5a63a1b5b290d9a73035a6674b5b31d0d748cd749d187587335b3466b5a31d633ad186762eb139748c3ac1ad3a568cd69d2e935a2d69460
  decide +kernel

theorem part_lllllllllrrllllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllllllrrllllrrl part_lllllllllrrllllrrr

theorem part_lllllllllrrllllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllllllrrllllrl part_lllllllllrrllllrr

theorem part_lllllllllrrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllllllllrrlllll part_lllllllllrrllllr

theorem part_lllllllllrrlllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4b4d696b48cd535a5cb926e5c91aae71a62d355a1b0
  decide +kernel

theorem part_lllllllllrrlllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6aacd56a9d50d5a8e9c353aa969a35b25ae49ad7261d2ea4dae593069ab953aa355b2cd1b96999a0d1b2e91ae4aeb4a52ed1665ab598d8d8d98d58935a0
  decide +kernel

theorem part_lllllllllrrlllrrlrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acda66d8c72e472e4d46b93a3950e8d5ad8e39394e54635b4ad175a56b4a2354dad19d49a8d5b38d87646ae58ea1b53a8d5ac9d41cae86cd1acd635a366366699ac8d969ca355a9b1b60e874b37232d696c9cb92c6d7211b52b6564da1e2cd335724d565a0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x738d8e71b0da71b30d3569b1639699e4e3939616b34d35a5d27272d346acd438355a96aa72daad10d99a96a6d2dc91ad30d6a6db11b4e86d3a391b2d9a4d68d5a6d069b33662d5356a5a8d5ad0e556aa9d431aae52da5a6ab446b3392d535a0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d4ae5335a6c35a5a6b47473b41b36361ab51b54cd5a630eb28ea6ab536587a0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1aae9c5a8d9b1a6cd26ae70e371839cad36966a0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72d2e5c93569a6d361b38d635b1b06d51b5356cd0d86d6cc33711b362da6c4b5a5b3624dca5ab6520
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8d98d66c6cd86b360db4d8d9c0d6b1b34d4d9b1b36073669a6cd8d680e6ad35a1e1ea8f540d69b3635a367071d5b48f906da8e390d666c6cd8d9c366c6cd81b66c6cc1aad9a6cd1acd9a0eb3506d996b43a8eac98366c6cd873361acd8d9b06ccd8d9b0d9b1b3606cd366366c6cd8366b34399cc6cd1acd9c366c1b36366c366c6cd806ad4d68d8d69b346b4d6836ad19aad9a6c8d5a6cd36601b36366c366c359b30d9a6cc6ce36703599b34da1b586ab66c6d0d699b363a035a6b467536a1d4baa6d501acd8d9b0d9b1b8d8366c6cd86cd8d9b0369b1b361b36366c0d69ad1ad35a1b5a3ad07336366c366c6cd80d9b1b26cb646ce3670d66ce06cb93671c86b4d68d5ac3670d66a6cd36600
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lllllllllrrlllrrlrlllrllrlrrl part_lllllllllrrlllrrlrlllrllrlrrr

theorem part_lllllllllrrlllrrlrlllrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrllrlrl part_lllllllllrrlllrrlrlllrllrlrr

theorem part_lllllllllrrlllrrlrlllrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrllrll part_lllllllllrrlllrrlrlllrllrlr

theorem part_lllllllllrrlllrrlrlllrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cda8e3c70d3964d5a6b46cd35399b06d5ac1e274d5b3438d0dad1c6c7538ea741acd1ccce6351b34d9a366c366c356cd1b3366c0d99ce0d56cd1b4736872e03572cd2355d4dccd350ed9a6a0f1e0d3c7191b8ccd4d56cd3661d1aae71b1b343666cd8d6c0754cea9d66072ea9d5a0d8754e3aa7660dc36606b959355b535b30e750f0d94d9580e6ab56871ea8f50355ca9ab34e71c69ac1c74ecccd0f5078b0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrllrl part_lllllllllrrlllrrlrlllrllrr

theorem part_lllllllllrrlllrrlrlllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lllllllllrrlllrrlrlllrlll part_lllllllllrrlllrrlrlllrllr

theorem part_lllllllllrrlllrrlrlllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72b5a6b46cd684ea3996b4da2750d9b16cd8d9b09ad91b362d6935a0db63897949ce2d69cce61ab9984f28e56b4e260
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad8e36369b691b86c399a6ccd8399a6e538d986ae660db49b97246e86c6e54e3c9c361b334d99b06ada9d1a36a3670da6d1a72b61ab661ad836719adc8da3036b471c9b59a3a8d5b2d1c0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a36b437470e5a6ccd986e5c872e4d99b23572e40
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9b0d69ad0dad1c366c6cd86cd366c1b36366c3669ccd80d75a38e70359b31ad1b5a386ccd635a366c6cd86b4d9c06b97380d9b1b346cd36686cd8d9b0d69ccd81b3636359b1b3606ce39c359a6b4d681b334d68d9b1b386b3670356ce390d9c7386b5a6a036b1c726b358da35a6cd86d681b86b935ab64da0d86b363635a6cd86d60d66c6c6cd8d9b0d9b1b380d66d2dad1c0dae4d1b9726b073b520356b4d9b0dad0e61b51ab5a6b46d68730da86b4d68dad0d366c6cd86cd8356d68c35a6b46d6869b363670d6c1ab6a606ea718e37331c3996cd366c35a6cd836c706eb4718732d66ce1ab646d8e0dd4e300
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e6638d738c70e666b4d9b0e9ad0dad1c1b46d638cd66cc6b46d68f036a0da66d31adac71c8e35b91c0e6731b538da9c1ad399cc0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrllrrl part_lllllllllrrlllrrlrlllrlrrllrrr

theorem part_lllllllllrrlllrrlrlllrlrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrllrl part_lllllllllrrlllrrlrlllrlrrllrr

theorem part_lllllllllrrlllrrlrlllrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrlll part_lllllllllrrlllrrlrlllrlrrllr

theorem part_lllllllllrrlllrrlrlllrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x72d3666cc3573390d69ad1b5a0dc5a73336b4751b5a36b40d8e667533ad1c186d6b916c87339373271b94e0d5b38d980e57ad1c0db334751ab53876745a3a8d5b538e47506f20
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrll part_lllllllllrrlllrrlrlllrlrrlr

theorem part_lllllllllrrlllrrlrlllrlrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd69ad1c396ad4d96c8dad0366c37466b4d68d872d5a9b33661b5a06cd835a6b46d686c6b6366c35a6b41b61ad35a36b43670d9b1b31ad35a0d6c0d9c6c6ce361b34e3669b03669b346cd86cb64d9b06cd8b66c46cd61b34d9a366c356a6cd83665b362366c1b362d9b12d9356cd896b21b2d696368d96b4b1b435969acb503666cd1cce61ab535a1b2d4d66b0e5c9b340e9ad19acd361cb566cc6d681b361ab338de8366c1acd35a3670d5acd0d66c36a67381b368d8d9b1b0d6726c6b34d606ccd3569ac3728d9c35a3a5c9b0d96b1b46b361aad4d681b2d9399a356a6b435a6cd1cb4d680
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b538da70d6ce3471ab671a360e6731b94e3729c0d9b1cce61ad399cc0e71b1b5a36a1b1ce34dc346b4d68d8b4d69ad1b1686b3a99cc33579135a6b46d6875386b4d9b0d69ccd8366c6cd86b4d9b01b5a1ad35a36b439c356b1b5a1ad35a356cd80dd01b4e369c3569ab436a71b4e1ad9b5a1a368d6ce31b4036b4751cc6d68ea35a6b46ae5c80da66cc6ad9c68d8d5ae346c1cb4dca71b306cd8e6730d69cce41ad38cd356a6c5a6cb435758e8e639c6d4ea0dd0e9c60da66b1ab4d686ccd35ce31b1b53807538e70e5ab5a3a80
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrrl part_lllllllllrrlllrrlrlllrlrrrr

theorem part_lllllllllrrlllrrlrlllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lllllllllrrlllrrlrlllrlrrl part_lllllllllrrlllrrlrlllrlrrr

theorem part_lllllllllrrlllrrlrlllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrlrl part_lllllllllrrlllrrlrlllrlrr

theorem part_lllllllllrrlllrrlrlllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrll part_lllllllllrrlllrrlrlllrlr

theorem part_lllllllllrrlllrrlrlllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x72ab4d9b46ce86b61ab68e866d329ae4cd6e93a1d0b5a66ba5c9a3a183caa8ead6c9b5a43aa3b8b544cf2a9518
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5a3a369c36b61c748da37299cc6d38e4d9b1ad86ce0f2e43c9ad8da35b1d07699b4e01ad36d38e471d68e073355b38e4e5c87943674c1cae5335b350d9b1ad86d361b34d68d9c1b38e70d9c7381ad8db0d6c760d99ad3a0d6c6d86b636c1ad8ec35b1d80366c6d8e39399c8e5728e5c9ad1cb935a03666ce398e71ce0d9c72738e703671c9ce3906b55aa681e4b693972e4d9c73838791ae57293a0356b533698db3619d23a0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x752e936b471b63838d749d4b6cd1c1e837299e31ab935a66cd83a3a6b5a6877206adb45e21b968cda71c9b35c35ac369b079720d6da71cc306b9368e3c9d1b8366ce1b1b1b663a3731d0365a7333960ec71c9ce391b51b36366c366c359ac3666ce1ccd981acda66ce1ad86e01ad6cc711abd1c638f466c74d699b3636c0f4b69c0eb69c1e81abae450e59a74ce4d86b472e4d723a6b90d70d699b3635b06d61ad3366b1b60d6cd8d681ad6c70e35b4e1d980d9a6e98e8f49d0e9700f49b598e365cb935c8e9d0c76403969d4bc9356b1c6d663838e9aecc61c0
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrrlrl part_lllllllllrrlllrrlrlllrrlrr

theorem part_lllllllllrrlllrrlrlllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrrll part_lllllllllrrlllrrlrlllrrlr

theorem part_lllllllllrrlllrrlrlllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8da2e5a72e44dc716cd8d9c366733830ece2d69b4439c7259b36366c2d9c738476696a83656aa732d731b4475a86aad36c6d1738cd71c3678c23ab40
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb935a339726b46367386c6e70d86d38db1c1b68e36b470f17621b39c363731b0d9c6d3836b46758c762ec40
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb4ce5a635672cc366c6ce1b38d986cd8d9b0d9b1b381b363670d99b30dc6c6d361b36366c0366b4b9c731ae4355ce3939720356a9c6ce39399c8d9b1b386ce36703665b363981b357334e5a1e50366c72d2d66ce1b439696ce3670e5c81b3a741b38d696ce3670e5c86b2d9c6ce1cb90367380d69672b351b6368cd9b1b361b3636706d381b36c71738e635c8e701ab3366c6ce1acd9c1b86cd8e70d66c0d9ccd35c8dc395a81ad8e65acd9c36730e43672b5a5a0d69b3670db0d3671b38738e61ae63681b359ab00
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b9358e6397269ae4c3d1c66b4d9b0d66cc36b470366d2d35a5b6380e5a66b49acb591ad3670d66cc36c70d9c6ce1b3391b36366c359b3806cd65b4e1ab99c9ad00d9b1ab699c86cdd06cd8da5a6b4b59b386d0367380da9b46cda1ad58d6d8e2366b69c41b4e3670da6e646cda80
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrrrrllrll part_lllllllllrrlllrrlrlllrrrrllrlr

theorem part_lllllllllrrlllrrlrlllrrrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8d8db1b0db1c6d8e0db1c76387339836c6c6d361b63636c706d8e3a63b1720
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lllllllllrrlllrrlrlllrrrrllrl part_lllllllllrrlllrrlrlllrrrrllrr

theorem part_lllllllllrrlllrrlrlllrrrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllllllllrrlllrrlrlllrrrrlll part_lllllllllrrlllrrlrlllrrrrllr

theorem part_lllllllllrrlllrrlrlllrrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6370db1b0db1b1b638371c6d8e1b8e371c0db1c6d8e1d2db1c1b638db1c3b19d8c0d6d38c6d1ad8da1b4e2e5c9ad1ce0d6d68e34359ada6681b538d98d6c6d46cd81cce639c738366c733981d3369c374c39c69d33ac70399b4e839726b1ae4d61d339726b06cd8d9b0d66ce0dad1b60d9c6ce1ae61b36366c3669b3601b35c96d8e872e67386b900da71b86b1b363699cc74b56ce1b580d9d3c80dce26e646d368732d726b1a356b668db0c366b6c74606d368d8d6c6e711b3728039726b4674b1b3636366e1b0d66cc3666e386b90d65b39c386b646ccdad1c35d880
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrrrrll part_lllllllllrrlllrrlrlllrrrrlr

theorem part_lllllllllrrlllrrlrlllrrrrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8e8e63a58e59366c6d38e4d9b0d5a8d726d1cb4e67481b36a66c1ad5cad1d436c1ad8d69b90d6b360d6b347506b7298da369c35ab31d1d20
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd666c366b0db1b4366cd86d61b58e0db1b1b386d38e435b1b61b386cd8738e4e71c86d8e8db1d0e6b0db1d1b6386d3a36c701b34d9a366c366c366c6cd86b6366c0d5a9b336686e1ccd8d9b0d66c6cd8359ac6cd366c01d334d98ce5a6b46b4d683669b346cd86cd86ce393667381ab4d69b436c35b1b46b63686cd8d9b1b600738e4e5c8e71c9ae4395ca366c6cd86cd8d9b06b4d68e6b606cd8d9c366c6cd80d99b38e4d99c8d71ce1b36703665b38e406b4db62369b90d66d46b4dc835a6ac6b4db11b335a6b481d8e393b1c72356a366c6cd86cd86cd8d9b0d9b06cd8b66c43666b638e4d6c6d873835738835b38b67126bca439c7266ac6b4d68cd9b1686cd9b19ce2c1ad65936ac80
  decide +kernel

theorem part_lllllllllrrlllrrlrlllrrrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllllllrrlllrrlrlllrrrrrll part_lllllllllrrlllrrlrlllrrrrrlr

theorem part_lllllllllrrlllrrlrlllrrrrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b38d9c399cc397272d0e5c9b91cad4366c6adac74686cd5ac1acdac6d1a6ce3935c8d9b60366d3681b372c36c3672cd65ce06d81ce370d9b46da0e71c6ce3c073372746d8e86e0d6d235cae67226d0d9ae4e871b3596b935a1b95ad036c0d66b46d1ad4e86cda38d9ccb56d187600
  decide +kernel
