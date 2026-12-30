module

public import PeakReview.Proofs.MixM2.Part0012

/-! Mixed root 2, leaves 229134 through 246285 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlllrrrlllrrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd398e4cd6b1d3684d6696cd88d569aad1acd61ad361ad33466b4cd698d99b309accd668d68d98b59a9ad10e99a5aa6b4cd358b56690e55aa6cccd2d6691ad50
  decide +kernel

theorem part_lllllrlllrrrlllrrlrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e370d9cd8370f4e388d66cd339b135a1b956a1ab9568e0d71d3a39839b38739d0731ae6373839873635a6c6b0e6c369b1b3346d06cd9c38d9cc6356a6c6b3606b34cd9b1369a36696a6cc355b326ad4355a6b47306b35a366b4365a9ab46b4d603d4a7946b536a3656a6b42b6994e5c95acd8a0
  decide +kernel

theorem part_lllllrlllrrrlllrrlrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36369b4371e0d5a8da746d3707872e62d1d359a369b1ab343a9cd874ea36703a6d1ce0d99a9cccd8d6351cd4e66a0da6c6a6d331b4d86ab54d5a80e6d4d87986f83c1b8b66c6d86b50da66d3a36a072e9e1cc3b0e5e386b61d3a39d0da746b58d6cc072e71d0399b89b473361b6335ad1ad84dca3a6738c6d074da339c4e65a3666c35a6699aa6cd8b47333539c5a00d6c6b636719ce31b2d981b2de18d731b2e66c6c359738d8d803b4768761e8e3b0738f0d743b1d873c1b4ec3666873a37439b3603ccbc710d99b346ccd3366c4d6c699b3621ccd56a86ab65355aa369b035b31dc586ccd8d669cc3666cad0d999ab1ad3600
  decide +kernel

theorem part_lllllrlllrrrlllrrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllllrlllrrrlllrrlrrrl part_lllllrlllrrrlllrrlrrrr

theorem part_lllllrlllrrrlllrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrlllrrrlllrrlrrl part_lllllrlllrrrlllrrlrrr

theorem part_lllllrlllrrrlllrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllrlllrrrlllrrlrl part_lllllrlllrrrlllrrlrr

theorem part_lllllrlllrrrlllrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lllllrlllrrrlllrrll part_lllllrlllrrrlllrrlr

theorem part_lllllrlllrrrlllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d69a8e9c678e70d86b66399b40d748
  decide +kernel

theorem part_lllllrlllrrrlllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lllllrlllrrrlllrrl part_lllllrlllrrrlllrrr

theorem part_lllllrlllrrrlllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllllrlllrrrlllrl part_lllllrlllrrrlllrr

theorem part_lllllrlllrrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrlllrrrllll part_lllllrlllrrrlllr

theorem part_lllllrlllrrrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d3a3dc5a47a85e3c2e66e637309e710f15af3864f320d6d8e39b06dc6e06e38d9b0dc71b3703b1c6cc9ba3c3664738d59ac39d1ad34e6601e4f2399b38733539c6a06bb1c2f384d66c73317366c22d99a5b3349aad66911ae7873c1a6e34cf1b6860e5b8e370dd1c6b27340e59ac5cd62d39a5a20fab50af95ca14178af385e8f4396b48e1f515a08
  decide +kernel

theorem part_lllllrlllrrrllrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b6cc76583a6ba4e9738db83035b8c6b961cccda6c63659ce6c2c0
  decide +kernel

theorem part_lllllrlllrrrllrrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad98e99b8b435b31b8e71c38dce1ce1b80e99a6b638d86e39c2d369b31721ce339c6c371e1cd8dc1b6346d86d8e8d6c6c369b0dc9b600d66b1b2d365c86b35a35a6b640e746e86d35a39ad06d35a369ad0359ac72ce586cd3726e1b1ce381b4cd8e668e6c5a734b43671b31d38d9c398e6c397269b806cd8e5a6b435a71b93a06cd635ac35a6b46ce5a0d66b46b4d680dada1ad91b1b8d9a6b4356c8f1c1e4b9396c96d21ad6370da4e5369a359b1b1b31a9b4d98d68355a9aad5416b4d6b0d6cc6cd609b359ac35b239c39b61b46c365a5b26b4b90d699a6a736346b2cd9a1ad535a0b5a6b361b3366359ac10
  decide +kernel

theorem part_lllllrlllrrrllrrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cd9d61ad6cc0d9ac6b4d66c0ee1ce7039b1b61ad3668d9b33981b358d66cd81ce369b4369b36035cb9c7097926b4ec39c66e31b4b4e582dc6b35a10
  decide +kernel

theorem part_lllllrlllrrrllrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lllllrlllrrrllrrlrll part_lllllrlllrrrllrrlrlr

theorem part_lllllrlllrrrllrrlrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x770ed83635cd6686f0369c739b1e0d96c8f1b07c9e44738d71b0e8e6e1d86cd8d6c35a6c1e33974e035cc6e46b39c6c36738e703669a6b1b358d6600e9d3a8e9cb96c80dc7178ed0e760f1c39e1b86d366b0e6b606b9c06e7438dd86e1e3c1ba3c371b60d69cc6ccc39e1b8736c01cae71b87278e36c6c3839b87c1a6e370e70e761b839c6c6cce6635a1e38db46e0076368d8db1b86c3d1d35b3071e3a75838374e86e6d06cd6359a1e3c3706d8d66b0ec6b5835b1b30e66e0399ad1acd8e61b34d1b63706cd636668d9a371c1ad98d9b0d66cc6b43c73a0eb1ad1ad8d86f01b3636366366c6c36668db1b31d8da1acd0d9a69b49a9b4d63a6c36601da372d660f1e5720d69b1b3346b34e5a399c66ce300
  decide +kernel

theorem part_lllllrlllrrrllrrlrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6f1399ad871b71ba0cf8786ce35b1b606b80db26b8cf878678ce74783a03ba1f03b46f1c5b98c1e3ab41ad35c66e30d6c674c73a3c366b60d8f19b61c0d9d3391cb4d9e31c6b6301b8dc36c6b5a1cdb00
  decide +kernel

theorem part_lllllrlllrrrllrrlrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllrlllrrrllrrlrrlll part_lllllrlllrrrllrrlrrllr

theorem part_lllllrlllrrrllrrlrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1db43b60f18d9abb86399c9ce36c3076c0
  decide +kernel

theorem part_lllllrlllrrrllrrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lllllrlllrrrllrrlrrll part_lllllrlllrrrllrrlrrlr

theorem part_lllllrlllrrrllrrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79d0e2d739c70e3e2d07741d6cc3d960eb46b71b8678e35c3035a6b3586ce3366637169b8b039e1cf06d8d9ad01d5e2cf1e86d89cc1fa2b941768f420
  decide +kernel

theorem part_lllllrlllrrrllrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lllllrlllrrrllrrlrrl part_lllllrlllrrrllrrlrrr

theorem part_lllllrlllrrrllrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lllllrlllrrrllrrlrl part_lllllrlllrrrllrrlrr

theorem part_lllllrlllrrrllrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lllllrlllrrrllrrll part_lllllrlllrrrllrrlr

theorem part_lllllrlllrrrllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6dd0e2e793974e1cbb34703974e1b381bb1b07575a3a1b9c10dcba0
  decide +kernel

theorem part_lllllrlllrrrllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lllllrlllrrrllrrl part_lllllrlllrrrllrrr

theorem part_lllllrlllrrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrlllrrrllrl part_lllllrlllrrrllrr

theorem part_lllllrlllrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrlllrrrlll part_lllllrlllrrrllr

theorem part_lllllrlllrrrlrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b9ac2b7453672b4e5615ca366cad475615d329b32b536568d566ab0ad50
  decide +kernel

theorem part_lllllrlllrrrlrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d98ecc36cd1cdb1c83c6cd9a72c0da6b358735a0db46b4d6874d6a1b343734d4736731c86d9c9b239b369c366078cd9b1ce87386ce31b3639c3663941ad359ab0d5ad07335a6b4356ad0d9c0d969b3346cd3364db1c721ad5a6a1acd399b1a6b30db2d06d8e3a61ad5a336a63586d38e70d8d9a63674e1b61b4e0d69b3391acd969ca1b39998d6b3341b361b8dc31ae58da8d69cccd46b665a0e71b4e8366e1b80d699b26d38e46b55a8dab0d6ac6d435a366c6399b58e86b986d380d6b1b46b58da1ad1ccd8d1ace58d56a359a6acd0d59a6b43a71b0d6c71a1d2e4d8d698d66b1ad1b31b31acd0359accd1ad961acd58d6b0356a6ad46b561aad361b340
  decide +kernel

theorem part_lllllrlllrrrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrlllrrrlrlll part_lllllrlllrrrlrllr

theorem part_lllllrlllrrrlrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e38e70ec761d8ec0ea6738e969cb0ec746b4e5a0399ce1b5a8366b1ae638e7470e71c6cc1b36b1c74c72cd41b358ec0d699ad27334cd9b186b35a5a1ad5386ad6935a39836e1d86dc36e07a6d0ec374e86e9d406b98f0f0d9b1d1c9ad33435b319b58c6d2e4d696d20d9b1b3364d9b1b341da86cd8d6a36635a6686ce3663b29d960d9b1b361cea83596b49ad2d6901b8e36d1b0d672cd46b4d8e36969a81ce3c70ee0db1b361ce0db1ad61b1ccc3c71e386e706cd8d56a8d9a1accd68d8d98366c6b33919ad89ad2d46b4b4d46b334d6668d55aac355aa70d69c68d969a0e56a762b51aacd5506e339339c6ce13b1c69738e708d66969aab0d572a6c366696a9b1a0
  decide +kernel

theorem part_lllllrlllrrrlrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x79b60e366ce6366e306d686d35ac383ae68773075a1ad99b8c6b710dad0d5aad1c0
  decide +kernel

theorem part_lllllrlllrrrlrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrlllrrrlrlrll part_lllllrlllrrrlrlrlr

theorem part_lllllrlllrrrlrlrrllll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b1acd60d9b0d9ad1b35868d9b31b4da19b4dc2356c9ad45b3626b4d68b6690db46d86cd639b06cd1ce366c31d8ec369b42e71ce11b2e4d5a8b66935a6b45a0d9b386d869ad8d8c6cd8e70b66c46d38b94d69b1686cd8d8d3366c6cd84d995b362359a5a6aac0
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b364f1c8e66cc6ccd1b35b0d9b035ab4c369a9ccd351c35b2d1c6b4c3569ab4746b4c7334399a76334676334e6c668c6b95a3359a6acd186b2d69396c83666cc6b346cd6c366c1b3366359a366cd86cd81cb4d8d4d9b18d99a6c6a6d36306ccd3536669a8d6666b34c1acccd6663566ac35a6c1acd635a366359876334ec668d5ab0e6c669cd8cd1b32b67160d95a6ccb46ad46acd355a356b0365b26b640
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cf0ec78798ec1ad9839c763b08e67386b34d59a86e35a1b4da360d9e3c1e33b18d66e38e41ce39c3b1c76386ccd98d99a6c81b36359a8d6c6b35835ac6d1acd635a03b1c763b0f31d83699a6d38d81ccec7611b36355a6ab4366b4356b470763c398f19e31b3636364d9b1b1b20d9b1b361d8cec636669b26ccd3640d99ad1b335a1acd8d66b00
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lllllrlllrrrlrlrrlllrlll part_lllllrlllrrrlrlrrlllrllr

theorem part_lllllrlllrrrlrlrrlllrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b399c8e8d9a731cda369c371c879660da66b359a3a0e99ad63a1ae60da66b36672386b6986b936839d1b386e347370d9b0dc7341b4e39394e746cd87886d8d9b0da6c39b1b30db1b39b06b4d87363660d726b46cd86cd8c6cd98d9b0d9b0d9b181cb34db1b61b3874e30d67638e4e643599a6ccc6d38d358d4d69ac61b2d394d99a69b36206b358d68d66b1ad0da71ab53581cb396356a366726ccd91ab5835cac746acd9a58d6a0d66cc6b40
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74d6c35b1ce371e0d6b40da6d1b398d672cd06ce36b1b40e746d3731b41b369b4366cc0e71ce4d873636371b6370737181e3c3a7839e1b878f0dc1ce36371c39cc6c6cc6d8da3601cccd69ad0d9a6d8b4db16835a9ae561ad3535a6b406d8e5ce4e0e66c6ce3670e5a6cb640d6c6cd686ce359b00
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_lllllrlllrrrlrlrrlllrlrl part_lllllrlllrrrlrlrrlllrlrr

theorem part_lllllrlllrrrlrlrrlllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lllllrlllrrrlrlrrlllrll part_lllllrlllrrrlrlrrlllrlr

theorem part_lllllrlllrrrlrlrrlllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce3c70dcce1b66703b1f19a1e58f38cd906b358d69ac366ac6ad35680d9cc763b074ec3b1d835a6b474d680f1c78e1b99c373381b2e6c6e38730e96b639c39839c5ce39c6c3661b3638e71cba70d86cdc40d66b1acd61acd63566ac073398ec760ec798763cc1ad35a366b403d1e1f23c1cea6d660738e70dce81f23c3e478366d718dae30399cc6ba740738e636786b83d8399b1ce39c1e0d9b19b3631b2d3656335a6ab460e5c99b2d931b2d93596b4836761b1b3b0d86cb5a6b46c8d9b1b3635a3660738e70e66e0d96cd8d46cd8d66c6c81b34da366c6d0d59ac6d1ab3563a072e4e9d94365b274eca0d6c9b2d900
  decide +kernel

theorem part_lllllrlllrrrlrlrrlllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lllllrlllrrrlrlrrlllrl part_lllllrlllrrrlrlrrlllrr

theorem part_lllllrlllrrrlrlrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lllllrlllrrrlrlrrllll part_lllllrlllrrrlrlrrlllr

theorem part_lllllrlllrrrlrlrrllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b38d9c3a74366b51b60da71a399b1ce3a706cd6b0d9b1ad3581b38e70366c74e1b568e1a9b34e6730d6b346cd660d0d96729b32d946acd561ab54e1b4e351acd1acd4cd66b18da66b34c31aad355a3566b0d5a6c35a69a354d699ad31accd6610dacd58787358e1ca759a3a8e931acd63364d58b5699a6b10e71b1a69ad638d31ad32d99a691aad355aa0
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b371c3cdc235b86b3568738d72c1ccd8371b86d46cf0d9b60d9ae3607c71d8e11ce370e669ccc7334d4e6c60d9accd660d69ad51ad80d9a731b8d9371c86b65a6b06cd3a746b4c36ccd906d38e9c1ad5a3ac35ac750d686cf2366c6c366e61b6360e746ad4e70d98735b50d9ce1b3660399d31b1ad31ae9368da706b58d6c3569b1b30db1b561ad35a036b4c6d1b334d86d5a36c8d9c69b06b58b9358d668d99a6ce1b31b3340d969b363635986b36c71b21ab3558d66ac0d96729b334cd9b11ab4d5686ab54d5a86d4e8d80ecd68a75ad146b4d6a36a2b5a6535a9ad46ab4d95a15b34a0
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1da3ad43b0eb4768760d99ce387366c6c8786ce369cc35ad2c39b1c3599b331c6b4c1ce38e71c366c6b35878e39c371c72c0ecb64366c6cc6ccd2d9b1366699b3621b38d56a86acd5355aa35980
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x739ad1cc3b30e6cd68e61d9836c71b3636c371a86d8cd9b1b61b8d40e7873c1e37074ec3c6e0d9ce86d68d6cc0d9ce1add0e701af1c3730e99e386b98e96ccd81ae70e9ad806cd8d9b0db1d86d8db0738dc371b835a9d1ce03c7873c1b361b63b0db1b60e99ce1cce9c1acd635a366b401ccdc6c4d8e66d8d89b436c66cda36709b1b63366b46cd84dca0d9b1b619b36272b1b3639b0cd9b1395a1accd3354d9c58da6699aa6ce2d00
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8e6c6d0d9c6cd8da0d96a3c7a1b1cf0f1e0738e70d9b1ad635a07336399e38399ce1ad3666ac06cd8b9e1ce11b336668d9b1b1ad361ad334366b47361ad8d9b0d9b1b360d9c0d99b334738d8e70d9a6c35a6686cd68e6c3666cd86cd366c1b303666a6cd8d8d98d46ccd4d9b1b1b31a8366c6c731a9ad334c6cd8d8d98d4d69c6986ab5355a80
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lllllrlllrrrlrlrrllrrrrll part_lllllrlllrrrlrlrrllrrrrlr

theorem part_lllllrlllrrrlrlrrllrrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8d8d9c7360d96c8ecc6e3639b8371b8738d81b6711cd98d4f1cc639b1b3346b638e63a668735a366c37473a1a8399ac66ccd93a6690d65d38cd3651acb5580db1c73c730f306ce36786cd0db1c6cd8db0d9c6a07c5a39e16ce70f1c39b183ce370c738d8ec761e36c1ccb50365a6cccd8738d8b9936c699cb06ab4dc7199cac365a5cb26b4cd33366c500
  decide +kernel

theorem part_lllllrlllrrrlrlrrllrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllllrlllrrrlrlrrllrrrrl part_lllllrlllrrrlrlrrllrrrrr

theorem part_lllllrlllrrrlrlrrllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllrlllrrrlrlrrllrrrl part_lllllrlllrrrlrlrrllrrrr

theorem part_lllllrlllrrrlrlrrllrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllrlllrrrlrlrrllrrl part_lllllrlllrrrlrlrrllrrr

theorem part_lllllrlllrrrlrlrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllrlllrrrlrlrrllrl part_lllllrlllrrrlrlrrllrr

theorem part_lllllrlllrrrlrlrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrlllrrrlrlrrlll part_lllllrlllrrrlrlrrllr

theorem part_lllllrlllrrrlrlrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x793a36731b39c1e8e9d686ea06d36730db8e03a7873c1ce39c36e0d9ce1d81ccec761b62e936cd16b58874e8d69d2e403a786cd8738d9b06cd8db60d9ce86ce60db1b61cd8d6c06cec6d6873a1ae4da1ba3636981ce36639c6cd83763873c474eb0e743670739c3b1d8eb039c73a1b3700da66b65a36c8e70dac5d26b43ac75a1d3ac1cba4dc8039b1a6e31cdb0d9b0d9b0dc6d86ce06acd749b45b4c86e3636366c639c738d86cd8738d9b0d6839969cb4e5a2d9b106ccb535b1b1a6d388dab0d59a9b363635366c6c686b3657280
  decide +kernel

theorem part_lllllrlllrrrlrlrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7672c3b370371b1ce399cb91ba474e81b39c39c78f03a7986b5a3672e43ac6d5a00f1e1cf0ec1d8e71b39c3364db172039e1ccd1b3b0dc6e1ac1b4dad1b91cc72e4d81d3b8a39d2b9503669ac6cd8d986b98dc371b0d9c68db1ae61b8e741cd8d81accd367135ad19b631ad1b26d2dad135d23907334d4db471b8c72d0d6666b58b4e58c1accd9b19a36ca35aa6d40
  decide +kernel

theorem part_lllllrlllrrrlrlrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lllllrlllrrrlrlrrlrl part_lllllrlllrrrlrlrrlrr

theorem part_lllllrlllrrrlrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrlllrrrlrlrrll part_lllllrlllrrrlrlrrlr

theorem part_lllllrlllrrrlrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e3c78366e1d8ec1d36b0db40e71b8dc1e8f0dd87373806ce70ec761e63cc0dad1b359b06d8d69acd98036c6d1e8f073c363b1c3ac74741b70db0db1b60d79a1b68dcd81ba36c7980f1c6c798f239c1b395ca36b43666ab5935a00
  decide +kernel

theorem part_lllllrlllrrrlrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrlllrrrlrlrrl part_lllllrlllrrrlrlrrr

theorem part_lllllrlllrrrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrlllrrrlrlrl part_lllllrlllrrrlrlrr

theorem part_lllllrlllrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrlllrrrlrll part_lllllrlllrrrlrlr

theorem part_lllllrlllrrrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74e8de2f38769057c4f56c90bc785ce3a7613b8878f0b9c7636c279c41b99b1ce39c1c8dae630d6cc96ad64a36b66878e39c3c71ce0d9a733591b36366b35806ce6731ab66a0798b731355acd622d996b349ad510795f50a08
  decide +kernel
