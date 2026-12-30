module

public import PeakReview.Proofs.MixM2.Part0017

/-! Mixed root 2, leaves 316798 through 334477 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrllllrrrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72ee18ee1c75b1b360ec0f1b871e9ad83746d0f1b81e760f1a3c7239b363674c1e6d8374707a6b60f840db367306ad4d5a6a39ad40da6cd98da67c3936076b4369c0f4d685d689d69ad0cead611cd6c6cd98369ad86b90f35b078da0e6cd3999b06b4d9a35a875b34366c0d9b337469cc371a734798eb434e7181da6cd0d66a6d0766c73360ed846ce75869b31ccc75a3b0d39c63a719b8c0eb46cd0ecd8d9b0681d6b0d69ac1f1c67a2c7a6b43934ecd61983d10
  decide +kernel

theorem part_lllllrrrllllrrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrllllrrrrl part_lllllrrrllllrrrrr

theorem part_lllllrrrllllrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrllllrrrl part_lllllrrrllllrrrr

theorem part_lllllrrrllllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrllllrrl part_lllllrrrllllrrr

theorem part_lllllrrrllllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrllllrl part_lllllrrrllllrr

theorem part_lllllrrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlllll part_lllllrrrllllr

theorem part_lllllrrrlllrl : start.l.l.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34b6653596a8d726d468e8
  decide +kernel

theorem part_lllllrrrlllrrl : start.l.l.l.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7a334d8e9b2d99b07361d6c89ac39b1e1cc6d34d1abc7868da6cb66c6836c9b6c83b1e0dc6b6664da878da9c1b4c0d978b3472b4e6d1e1a78b4c0
  decide +kernel

theorem part_lllllrrrlllrrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d69b360da6c3da1b0ed9a1ce1e30dd1b358e678e341ad366c35b21b5b1b360db1b41bc5e88e66c7b439c363c74e1b035a6cd1ad90ecd366c1b4da035e3361d4eb3581cdd607539b50db81cda356d26d0ed1b4e0db1b53878e41d8ec3b1e0e6e1d87368e6c39b03b1b34f1a6872ee1d83c6cc78c76369b0f1b2035cc7638ec781d66b0f8e1ad399a03c786c6d9a36d0e9b0e6e1cd81ab669b0f1e1cc736369b0f1cc3c73873901acec7878e0dacc6cd3c669ad00ec6b646b358b5a6ad13696b621cd6a3696b49ad07635b2359a5ad34e672689aad66b10e6d1aad6936803999ac76d0e70e63b5a19c8763c3b1e0ec6789cb436d1d8eb581b7075a39b59a0ee06da35a70ec68ed1b4c7880
  decide +kernel

theorem part_lllllrrrlllrr : start.l.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlllrrl part_lllllrrrlllrrr

theorem part_lllllrrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlllrl part_lllllrrrlllrr

theorem part_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrllll part_lllllrrrlllr

theorem part_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x763c3c4d9b1d876383b35a1789dad0b91b4d9b1b360d3b366863b34d9a1768834d5e2c6b363c59b06d4d83a6b34f166c1756b08e66c7a36361b5a74ce63a67304dd9b1b3608f669b3427ad44399b363a6731d5a82db36384ecd8e85d662069b935d30d9a6cd87ad1336376269b046ccd98f5a266c7a4cd82d6cc6cd3a10
  decide +kernel

theorem part_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlll part_lllllrrrllr

theorem part_lllllrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b2d352
  decide +kernel

theorem part_lllllrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2ce64d9b34d60e783d389d436a73398da46d136aa8ecb66c1d5ad069e66c6c3ad36683ab461cd5a3974e1ad4da0ed91ad8e6c0d9b0d66a738d8da61d3599a6a1e3681a36a69d9688f66334ea9d127a5235a731ce86e1ccad1b36a6c26d346d4d669b1acd4da1b985ab5536a26b4ca3a84
  decide +kernel

theorem part_lllllrrrlrllrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce363c7839b1b1d35b06b6368dc6c0d95cd8a36a6d535ca84da6d86ce8738d639e1b4d06cd359b343671ada074e398d9b4da1ad9a0dab1b369b01cd369b42b673661b9a146ad356b29ad9423669b34d64d9a6b4e4c2d5a6ad5136946b4d9b1b2e4d935a1ae358d696c9acd6689ae419ab654d5ad2a26d36a282
  decide +kernel

theorem part_lllllrrrlrllrrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3b361d9b06c6da8dab5a509ad358d3590dd9b0ecd83636ad946d5aa13550
  decide +kernel

theorem part_lllllrrrlrllrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x738e9d8398d9cd135a74b91b33b19cc39a76303a746c6c74cd89ad4ec67626cd1d33a6036674e89ae9d10dd1b1acda26d36a3a6d43991ccd8da7136b326d46d53a1b36884e9cd54ba5365a35635643b358d99cb0766c6cd81d9b1acd83b36366c06cf271d31ce0ecd8d9b03d33a6398766c6cd80798e6763c0d99c734e61b34e66cc0db46d3672b41b4e36703746ce663999b8d8d981b36d0d6d3039975a3b58361b4e398d9b8d86d81ad6368d6ab46d60d9b1ad86cd5a06bc58e66c6e366c39ce0e7036731b38d66b00e7a61bad072e91b34e68e66d1cf0d0d9a78cd06cd9b1b0d5a9ad1ab4d61ad63607663a3b1e0d68e99b51d3b0d1b3639a1d8cd399a0dacc6ad358d5a8d5a601d68d5a66b31accd40
  decide +kernel

theorem part_lllllrrrlrllrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b64ed8d83a71b26e8d9b1b6036c9b337443c9b38d1b364d9b1a84d69cd2e5366c978e48da5d28d690eec1e1cd6c6cd83d35b01b5b1b0f4ec0d9b3a70e70766c6cd807a70e6c6b43ba1cd839b363706cd8d6875b1b360e6c6b40ed8e1b63598733a366ce1cda0d9b386d4e35ab43601cd9d3a0d5a9cad472b53a56a1ad4d6a80
  decide +kernel

theorem part_lllllrrrlrllrrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrllrrrrl part_lllllrrrlrllrrrrr

theorem part_lllllrrrlrllrrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lllllrrrlrllrrrl part_lllllrrrlrllrrrr

theorem part_lllllrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrllrrl part_lllllrrrlrllrrr

theorem part_lllllrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrllrl part_lllllrrrlrllrr

theorem part_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrlll part_lllllrrrlrllr

theorem part_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b53535a5cb26ad90c
  decide +kernel

theorem part_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d4e669d38636c9ab99b06ae71b0ec0da6c39e19cd4c6d326d95d28ec3aa98d691cd0da69d1cda63644e9b661d98e87a8e91ac78cb9ab476c868dc9b1b1cd698f1b4dc0e60e99b1d54c6ad4d6a0d7a389ccd3c74e1b9c1b06ad35683d1d31e21b536c39b83b1e0f1b53878e47330dc69cd31b49b2e6c7361b0da9b372701b4ec1b369b1a5b366389a39b1b2b99cc6b91cc4daa0e719b6600
  decide +kernel

theorem part_lllllrrrlrlrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3939c73835b1c9b639b0366c726e363710dc7364d9b304d9b87361b4dc39b073639c371ce0d9b86d8e6c1b363674d806e70e6cc7391d8d9c3c73039b706d8d6698d9b1ad393600d9a73706cf06ce639369a1b39c9b09cd8dc3c783674e1d36b06b639b606d8dc3a6e03669ce639a36686e38d9b1b34d86cd6700366a6b5398d6c9ce42d69ab59136946e35b235a6cd173335399b4c733426cd8b5a906cd4d9b31b3986b6637216ccd698d99b4c26b28da6b646e4d8d9a2d99b9361ccda61b8d8da9c39c738136696b4d6880
  decide +kernel

theorem part_lllllrrrlrlrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e38d8d9b87361cd8dc0dccd8d874e6c9ce46d3603669b63b0f1c1d98e6d34d9a035e3c361b4db34d06d9a39b660366b91ad35a2d69cce4d135a5b3621cda36696b3589ada41cda355acd3589b5439b1b5993680
  decide +kernel

theorem part_lllllrrrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrrlll part_lllllrrrlrlrrrllr

theorem part_lllllrrrlrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73666cd83b5b036d9a1ea0db1ccec781acd9a367341ba366c6ce6681e333b1d8730d99b1cd36836b46cd8e66c7300db46ad9b0d687a36b61b41e36cc70e74e06ad8d939b473a1b236b61b36399c1b36d4399cc0da69ad8e369b0d474db0d9ad6366c1ab66c00ee32747ad193a86b66d1ce16d8e236cd8d9a2d69b106b635a366c6ad355a80f19cc6d69b360eda0ecd366c1db34078e70d8da6c39b3367306d3635cc1d6cd836c6d0736cd0d99d3686b6683d46d8e806cd8f2a63666b4d80
  decide +kernel

theorem part_lllllrrrlrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x770e3b4d6c1dc0ed8d87741ba366c6c36b6366c03ce1b8d87639c1cd5b0e6b61cd0ed6c1b8d81e4e71a3d386e360d9b26cd8d1cd9b1b0d9b1ad00e67531b958d6d8cb941b4e35b1b540de31e33b68781b33c738730ee1ce1ce1da6cd836c6d0ee873601b3639d0d99b4c0
  decide +kernel

theorem part_lllllrrrlrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrlrrrlrll part_lllllrrrlrlrrrlrlr

theorem part_lllllrrrlrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b5e30e66c78dc363c7386c0d9b1b361b35a0f1b36367306cd68db03ccd1b3636c6c7306cd399cc35ad073666cd835ad1d80
  decide +kernel

theorem part_lllllrrrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrlrl part_lllllrrrlrlrrrlrr

theorem part_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrll part_lllllrrrlrlrrrlr

theorem part_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4ee0e78369cd439cc6d84ea71e53ca1d4eca1b88f19cc79d0ec39acd9b076d01ce70d8db1b0e9b31dc366c1cd71a3c78e01b398e6794e0d69acd680d9b1cd361b326d4e8e9c36b8c9ba50d991acdb647a1e38399b1b663738369b039c731ed193ca374a706ccd6a6cd00dc9e9c1b364e6cd8d81b939c6c874d98e6a6cd8d09b55a35cccb6643aa6e7190e711ad36364eb986cd8d70369a9d4d6c0dc6c6b626e336366439a6cdc351cda6135b3634b9b1b11b366c65ad8e886d9b1a4f3363486cd5a8836786e1b34e686d989b3398d91b35369b1b4d16b4d689b28e69accb5a6c4d04
  decide +kernel

theorem part_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrl part_lllllrrrlrlrrrr

theorem part_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrl part_lllllrrrlrlrrr

theorem part_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrl part_lllllrrrlrlrr

theorem part_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrll part_lllllrrrlrlr

theorem part_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d599ce28eb366c5b3483d51ead40f51c3b33a4d9d38366749b39c0e70db3649dc66e891275a761d3a1b1d5d3893b992244bd65ac87ad07a31bb2d1d68398736c761d8ec1ccd86e6b63613e9b608ecd9cc73827b36366c10ed93b3609d6c9d9b0417638ec4d9a3dc2791f4d9a13d887d3617623d9a6c2ec408f6333663e6731b09ecd8d9b047b363613d69ad087b2766c13d93b3420b67ab5138f898f59b0b479410db36363d27b244b669b1ecc5d23d98ba43a7411b55e93a25b3d2c7474c204e999a6abd92744ba925b33663ecd344e8e98ea617b335847568b4752f5235a08
  decide +kernel

theorem part_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab4ec5974b236c3b1d836754c6cd874c3a9b1b869b2d34d5a6d0e706b4d8d9985e32ec761a359b1e8b93609b5a2ed446b53ad0e70d39a9693b199d331d4d68dad0b64d56cd85c82da9d6842ec66763b0c73666b360bad91358d69db22f1363b34d66c1756a272c17669b34275b22d04
  decide +kernel

theorem part_lllllrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9a35ad236a6c369b1d8367c6693d8cd21b3a7506ce7436c0da733c61b358d678b41a6cd9b1b360c6b4ec71d88d9b1ed0b93c5a0cd9b34d9b04763c39b1d8371b8761b39c3b03b85a7a6b60bc46da6cd833ba13746cd8d9b066da6cd820d35c9e33b11b358e59dc2d068ec761d89d8ec3b11cd6c6cd82f35a139b36366c175b3608d678b1b358d69cb05d9b1b3609b3c59ac6b3582ecd8d9b0419ad3c59e2c7a6b42cec58302
  decide +kernel

theorem part_lllllrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d39b1b4366e1ca6cd8e5c8366c749b363c90db26738d931371b1cd8736368dc6c1cd8e9d0dc73a0d9b1d6c4ec86cd8e9d501cd9b0f360d3761b361cd9b06c366cd869ad8dc366c340d98d59b1b29b36367316c86cd36535a74cd2d906cd3a93c86e3636934d99b1b249b363a5ad2366c3ad1d83669d693a1b9c1e98ec0d6c6ce706ad935a1cd6c366b641b1e3363a761ce0d59b30d5ad1b3999831cf0e9d8398d731ad0cd9a69d2d35a1068
  decide +kernel

theorem part_lllllrrrlrrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b68d8e6c35a6cd86b91b8d8369b1a6e8d86cd8d8d4da6cd86ba40dc99e6d09b364d39ad366c11b9339c6c98363b1c763c1cd8ec3746d1b60770b4eda1788ed35b05dc26e35b1b360cf35a1068d9b1b361b5a474d6c3686cd366c368ecd1b06cd6368d94d9b1b361b4b66c4359b1ac6a9b36366c355ce3620734d36d986366788d69b1b269b6353681a7363b0e6c78369ad86ba47361ab536b48ec0f5169e2d1b5b0d9b1b360ce6b366c13ac6ad9b0676cd0830
  decide +kernel

theorem part_lllllrrrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrll part_lllllrrrlrrrrrrlr

theorem part_lllllrrrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ace58f62791ed13839b1d86cd8ec17368d8e6c35a6cd86b46d8d82366c74cd872e62ec71b63c10d9b1ccd86da368db0ed51d82d66b1b4b591d8755a3b046b3663c665d8cc83e98bb13a961d96a1d9b1c9cd8dd06cd3a4d69d3a04eb935c88753a8ecd8db0ec7609d9ce1d8763b041d38eae93ce0e9d827a64367b1993d8cc80
  decide +kernel

theorem part_lllllrrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrl part_lllllrrrlrrrrrrr

theorem part_lllllrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrl part_lllllrrrlrrrrrr

theorem part_lllllrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrl part_lllllrrrlrrrrr

theorem part_lllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrl part_lllllrrrlrrrr

theorem part_lllllrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrl part_lllllrrrlrrr

theorem part_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrl part_lllllrrrlrr

theorem part_lllllrrrl : start.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrll part_lllllrrrlr

theorem part_lllllrrrrllll : start.l.l.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b368da6d0d9d1ad0db16e26cb4369b46b64d6c86d368da6b906d35a2d9ad1366c5cd88371b85ae3689ce2e711b4b664d686b935a39c761ce136c6d85ae35c2359ac5acd89b2e640
  decide +kernel

theorem part_lllllrrrrlllrll : start.l.l.l.l.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f18f23b4db07634770f10de1cd878d86db0eb6366c1b360ed87a6d830378d9cc6ce9c0ed8d6c0739a35a6c39cc6cd8371b639872da4d687366c35a6c07a33cc7b1c1ccf27439c798e81e8d9d386ce9d00e6d1ce686d8db1cc36c6d8e681cb935a35a6c36c65b6331cae51cae5356a00
  decide +kernel

theorem part_lllllrrrrlllrlr : start.l.l.l.l.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1dc3c6cc39e3439d1d8e398ec71d3a0739b4369b586e06d6c6ce60db86e30367a760e71a1b8ee1b30739c3e31ae98738dcc6c36c6ce67206cd5a359ac36c6c0dcdb0738d9b3873366c0db1ad1ce803cc78786ec760db63b039c79b23e21d63738d5a03c9ec706ce9d0e71f18f201ce63a5d26b439cd1cb4d68371b6391ad3968b59b2d44db16d21b8db1b4c35ac5b35a272d901ccf1e0db4ec1b6876373509ec7836d8ec0ec79c6b06d9ce1d5a00d9b61b34dc739072d3539726b4366e1b5866d3a272a6b638cd6b1d18e95d3200
  decide +kernel

theorem part_lllllrrrrlllrl : start.l.l.l.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lllllrrrrlllrll part_lllllrrrrlllrlr

theorem part_lllllrrrrlllrr : start.l.l.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8f0e99ce1cce7039b1ba39c0ecd8e6cd1cd9a06e6c6d5ac039c6e370e6c1b34e71cd81d9a78d8f1a0ee36c36b3600
  decide +kernel

theorem part_lllllrrrrlllr : start.l.l.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllrrrrlllrl part_lllllrrrrlllrr

theorem part_lllllrrrrlll : start.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lllllrrrrllll part_lllllrrrrlllr

theorem part_lllllrrrrllr : start.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7638e71b86cd83b1c73a39c371b03b36366c366b46cd681d9b1b361d8d9b0db1b300d6d8ec1cce6c6d81e36c3b368e5a1d9ad03b3636c3b1a76300db36c1dc1da6d836c6d0ec7381cd9b46b436e35a0dad8f19b06b4d9b0d721e9b60db1ad01b6cd8dc6c0f673039b46d361cd8d98735a35a6d0db46cc0f174f638367638733a740e6b98d9d3806cd7235c9b0e6b46b4d8371ad91b4b5ac4d721cd6c8d726d0078e398f361dc1e39c3c0f5b0786d8d3b13b1a7621ece366c0f5b039b46cc6d8d1cda3670db1a00d9ce1b38da6c1b35a2d9b136716c86cd8da6d0da6c6e370e4366b16cd89b362d99073369c3996ce2365b26b4399b386ce366c46b2d99356c80
  decide +kernel

theorem part_lllllrrrrll : start.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lllllrrrrlll part_lllllrrrrllr

theorem part_lllllrrrrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f27b1c0ce71b70dc1b639c36b6873b01b4d8de26e4371cd86b4dcc676206ce8ba71365b21b398e672738e60d9b1b4da1b36371b8359e2e40d6a6b45ab535a89b362e7106ed0f0f5a1c36d686ec1bad0dd039b36c6b60c737368473a6b46ce63674e04e7366c6cd821cdc37839b1b363d066cd6c709ad358e674c75a82d9b363840d5a9ab50e66c6cd366873b84e7239da6b609bb10dc6e1e3c1da62ec4ecd8c5d9881b4cb5a64d96c80
  decide +kernel

theorem part_lllllrrrrlrr : start.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8ec39b1b60e6c6d86cd8e6c0e71ccd8738e69b40e65b389ce2e710e71d8e1b63c36c781ce39c39c6d381ccd9c36c71b8d83660d9b1b61b3636c1b370d9b0d9ce86cd81dc34f18eda19e2374da1a76347366c6cd834f35a1a0732e64d5a87638f18e6c761b63b0359ac734d8f1a6c0d6cc7336610
  decide +kernel

theorem part_lllllrrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrlrl part_lllllrrrrlrr

theorem part_lllllrrrrl : start.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrrll part_lllllrrrrlr

theorem part_lllllrrrrrll : start.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce8ec760e6e0f36b04f273a661e9c39b341b9e0f0e6d984da6b4d5a8d6a343cc79c1b63b0f31e0e6d81cdc35ac6cd5a1ce01ba7330d9bb0d8e6d84d5ad1b1c81e4db61b474ed08d9cb4d1b4d6d345ad49ca08da669cb31ce362d4d50
  decide +kernel

theorem part_lllllrrrrrlrl : start.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4b64d4d7386d361b2d935a0e5b16c9a9b2d92d9c64d696b20
  decide +kernel
