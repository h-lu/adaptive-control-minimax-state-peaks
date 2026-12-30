module

public import PeakReview.Proofs.BoxSmall.Part001

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7839 leaves, numbered 15215 through 23053 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrrrrl : small.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x79c2db1b961b58db38c1ce39c0e6b61e4e6738dc06d371b0d76331ccd8e66ce01e8fe10dcb661b5e34d01b3663761bb073c370738e70e71ce0359b31d38ec70e6730e67386b980dac72de13c6d86c738e06cd9a3578cc6ce39c39c6c00f25d2e939721f24dc99b370e6639c78c0f560e9ab356a13d1c7a23d89f11e93d21b3366c6c3666399d8d6c1b330d99ad1aa6ccd99cc35981d5a9ab506ad536a356a7509af24dc6e86e31cb91b34e6ce0d9a639c7303aad583a6acd5a840
  decide +kernel

theorem pass_llllllrrrrr : small.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1e3c13c786e37981e706d8e738d9b0366c7339c39c738738e700d9b5c86d8e9b8ce71803a7c8fc90df1cdc1f01fa2f1303ce0ecdd83c73c0dc73ac1b8e7601f627c47b313d6c206cd8e75b06cd9b36073b436735b01cecc3666b660e76706cd9b300f9c7382eb4d684eb9c175ab508ecc5d279c70bab53101f385ce39d83e03e4bda27903a73c366e838e7686d366cd81e39c07972679730baad584e5c800
  decide +kernel

theorem pass_llllllrrrr : small.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.r.r.r pass_llllllrrrrl pass_llllllrrrrr

theorem pass_llllllrrr : small.l.l.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.r.r pass_llllllrrrl pass_llllllrrrr

theorem pass_llllllrr : small.l.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.r pass_llllllrrl pass_llllllrrr

theorem pass_llllllr : small.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r pass_llllllrl pass_llllllrr

theorem pass_llllll : small.l.l.l.l.l.l.ok :=
  Task.join small.l.l.l.l.l.l pass_lllllll pass_llllllr

theorem pass_lllllrl : small.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e70aecd853798a355ca9e65455cd8ab5ab96854da9c55ab968d5a8a8a9d55cca9950
  decide +kernel

theorem pass_lllllrrllll : small.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6d335a64d53669b35a361b350e955caccd4d0eaa4d5aa94
  decide +kernel

theorem pass_lllllrrlllrl : small.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b66396e30dc9adb1836c71ad1ccd8cd46d38d6c35b1c6a0dc743969ae33546ad68748e59a72cd1ab551d26a36cc6b6c61ad98db306ccd9b0da66a399b3872d981b363a674e06b63356366c746ccd30d69d2d0d5aa7506b534db26c3565cb3435a743a990d5ad6933561c5ca5ad663356366e8746b4c35a74cd0d572cd136a64d5a9943b2a4
  decide +kernel

theorem pass_lllllrrlllrrl : small.l.l.l.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab35d8e3a471b54c74cd1d2d350f8cd350
  decide +kernel

theorem pass_lllllrrlllrrrll : small.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x74e8cd6c66cd8dc36399b1c1b33671ce1cc6b21d38d9d6839c6d8ec03753399e31ad03b271ad8f33981e71335b1c1ae9c35d381b36335a9a6b4d87435ab52356a669a8d9b19d38d8d96c86b56a61ab4cd350793a3a70eae8b53540e716ccd4d58e71ac6b06ea8733534d69a356c8f310
  decide +kernel

theorem pass_lllllrrlllrrrlr : small.l.l.l.l.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1af3863a5d9d3a0c374c6f3260e7946d8ad9b3617236c56cd9b0a0d70db721e1b62d1e3c36b4336b451bc6e1cdc0f30e71b1bac837336366c1e1ad3636341ab6c5d266d4a87548e5e89a9ba98e8795d291a74aad999a28
  decide +kernel

theorem pass_lllllrrlllrrrl : small.l.l.l.l.l.r.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l.l.r.r.r.l pass_lllllrrlllrrrll pass_lllllrrlllrrrlr

theorem pass_lllllrrlllrrrr : small.l.l.l.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b98d3671b935e630e9ba41b835b31a74e8e6396c9ac6e4e0d836731b363a74738366c1b363669d38d86c0
  decide +kernel

theorem pass_lllllrrlllrrr : small.l.l.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l.l.r.r.r pass_lllllrrlllrrrl pass_lllllrrlllrrrr

theorem pass_lllllrrlllrr : small.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l.l.r.r pass_lllllrrlllrrl pass_lllllrrlllrrr

theorem pass_lllllrrlllr : small.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l.l.r pass_lllllrrlllrl pass_lllllrrlllrr

theorem pass_lllllrrlll : small.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l.l pass_lllllrrllll pass_lllllrrlllr

theorem pass_lllllrrllr : small.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb9ae618db45b4a36c67363a6b474d770c0e1b3674e833a674da1aae5a910db15ca5ace8d6c6bc43b0e4d5accdc54535ad4950e4d7351c55ad35a8d731cb64356b3365434dad14d572a5479544ece8ba5254
  decide +kernel

theorem pass_lllllrrll : small.l.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.l.l.l.r.r.l.l pass_lllllrrlll pass_lllllrrllr

theorem pass_lllllrrlrll : small.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b38db1c399c8e71ba1b4da3c1b36364366c6b358d86ccd4733a635a6c730d9b1cc839578a9aab65436b455ae4d72329ab4cab5b31ad1944
  decide +kernel

theorem pass_lllllrrlrlrl : small.l.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7370e371ce1cd8e6d078366cd871d356a88e66ce6d0761b68e35b1ae47339c399b8c0db41b37439c6d36836d0d5ab472ad999a1c0dc6e1d3a3a741cd86b63968e5cc72e43966cb1b3336660d69ad074e3a6d0dc9a9b9360e6c355b2a7511ce8d9b983a6e46d36c8366c7360e5b386ccd91b8ce6e1b839b1c6d368d81b335b0d9b19a8d9c6c7336741b639b0d8e641ada635b4c0da6d1b64da1b64d8db26d06b4da1b2cd39b4719a8d55d32a340d9aab7150
  decide +kernel

theorem pass_lllllrrlrlrr : small.l.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce3670d9c6e38371dc1b6c3b07368db60dc6d876c036731b363986cd398dc6cd87306d8e359d8e39c1b5839b87361ad636c0db19ae66386ce6366c36c700e572d1e2d39721ad68e8ce58e95a8e5a6b1e2e4e5c86ccd3671ac6b306c6cd8dac386b3958d6b0e36640
  decide +kernel

theorem pass_lllllrrlrlr : small.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.l.r.l.r pass_lllllrrlrlrl pass_lllllrrlrlrr

theorem pass_lllllrrlrl : small.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.l.r.l pass_lllllrrlrll pass_lllllrrlrlr

theorem pass_lllllrrlrr : small.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6d35c8d9cc7339835b26b9c46cd36c6371a6ce6c3035ab51d8396e366c31b62e46d8cd9b1b39870db866e21b639ba0b69b351b5135b1d14d9b1d3a3a741b1acd6359cb0d5aa6b354391cce70d9a6d3434ea641cc3972729ccdb18e5a1ce2d94b6699b4d68c6cb07549ab953aa88
  decide +kernel

theorem pass_lllllrrlr : small.l.l.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.l.r pass_lllllrrlrl pass_lllllrrlrr

theorem pass_lllllrrl : small.l.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.l pass_lllllrrll pass_lllllrrlr

theorem pass_lllllrrrlll : small.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x758bb313a5d2363c6e1b1ae4d87333731c7381cb935a3396a69b5346acb5906cb93568d58d99a1ad368d9b19d38e70d65cc0d6a6c6ad3341b3366669cccd1ab50ead48d58d5cce6356a1d5a986b4c0d6b56a6334d6ad9319a356a0
  decide +kernel

theorem pass_lllllrrrllrl : small.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1af2f139c788dcba41d1aec5d2762e91b0e879c74e8738e741cb939720f30d763a3b18e746cc3a572d07981d2e93a5d20
  decide +kernel

theorem pass_lllllrrrllrr : small.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x72ec4e5c8d3731b39e1b81ce339b87370738dc760e71cec01b8e369b0e719b63730e7035c9b19b370e66b6836c6b60db91d986b6b0e86cec367401b368d6738e70dc6e1cf00d66d1b38ce747386e370f1e006bc786ece0eb6073c367a06ce974e80f62ecc4ec5d88e0d99bad8d835b335a0d9e5a1ae560d9ba1b3703c9792753a3a981ecc5d2758ba47035e3c36374e86e41f1789ce39c1b06aec761ce1d3a3a639d1cc0f8b939723600
  decide +kernel

theorem pass_lllllrrrllr : small.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.l.l.r pass_lllllrrrllrl pass_lllllrrrllrr

theorem pass_lllllrrrll : small.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.l.l pass_lllllrrrlll pass_lllllrrrllr

theorem pass_lllllrrrlrl : small.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d98bb313b3176623639b87646ccdb1b61b5a0ec8736c3b30d66ccd9b076606ec9764872e71354e5b39b0c74b50e556dc38b9486cce556ce2c91ad32d69936a2e51b63b0e6d1d60e71cec0eb17589e2f10d6b6631ad4793a1ad6c335a71354e96b631ac0dd299b3634d4d35b19a9a3556ac835996b26ad46ad26cc86ad972ab665a9266a835abd4968e0
  decide +kernel

theorem pass_lllllrrrlrr : small.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d2ecc4e9766236366d86ce6e06e2e6dc1b720739c39cf036738e90dd1d35c86e364d6c6e38e5a036a66b64d9b1b8e35c83ca06ce70e6736c39b6039c66cdc39b839c6ce1cf0dc7600e7386e70738ec4e5c874d730e6e4399b3c1b9c38e71c6e81cce74399b4f3201ae4d723366d86d8e35b3a06cdb0d9c6b66b406b9c3c8d6d24d6b6707661ad66ad43a00792f24d6ce71b3c827d2f2446cbc972e926b970d6b9b08d96ae86ba9070fc9480d792f24ebc4e5e2385e969d8ba4708e0
  decide +kernel

theorem pass_lllllrrrlr : small.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.l.r pass_lllllrrrlrl pass_lllllrrrlrr

theorem pass_lllllrrrl : small.l.l.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.l pass_lllllrrrll pass_lllllrrrlr
