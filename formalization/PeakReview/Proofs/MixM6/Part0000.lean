module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 6, leaves 1 through 17828 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 6

theorem part_lllllllll : start.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e2bd1394d5aec4bd25d6911b73582b9b666cd3414e9ae457c54d5b4a28dcb73611e4d68dae5506b94d69a8dab54369c15ad935d36688f435a66cd535aa0d5a99acd4d86cd829cb93968ae5b4d6256d5326cad45057d155d4d68aa29ad35a28d6b26ab5915ab2a9aa73636632b569535a55aa8d56a6ad0e52b5556a9aa535a542
  decide +kernel

theorem part_llllllllr : start.l.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1add33d84f45e88e569f8366b63a1b660ed383c9ab58dac1dc0e9ad31b61ad5d0dac01dc8756c89b750f03bc3e076c87713c16b3a9a6c8e9b1a9b0dad46b30da6c7361cd98d636c6cc1cd3c366b1b1b36072da6936d31cda681ab53995b28d5a9aad4356a9ad356a06b53a36a750d9cc346b368d66d0d66d10ea96e64e2d5ab13719369a83a674c6ad35369a80e6b9a55ca0
  decide +kernel

theorem part_llllllll : start.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l (by decide +kernel) part_lllllllll part_llllllllr

theorem part_lllllllr : start.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e2f384da5dab51cba4ec5d99a23683b603b345d689cb57b120d969aa6e3c399a368732ccda59b06ccd69b0d6b09aae5635ac35a9b446b55a3b0e9c49acdc6b47a741ac366ce30d9cce46d1acda6368733c60e71ccd86d1d3a3a1cb38d706cb935a1b3358d5b0d69b41acb54d4d99ac6ccc9ad0d9ac3a63b1906acd69a369935b1a8d69a935a9b1b38cd399a3a540e6cd92bb8c56b38a8d76540e95ceac6da72d14e0a6e95ad286aae971d256ce5568e8a8daab5504
  decide +kernel

theorem part_lllllll : start.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l (by decide +kernel) part_llllllll part_lllllllr

theorem part_llllllrll : start.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ea3569aad51d5a895d33a4a6b6537856e3671a28d95b29b5a3ad0ad69535a675856a82b55aa9aad51535b2d92e1ad95aa6c15ab5568a82
  decide +kernel

theorem part_llllllrlr : start.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x72bb3168d7c1b70ec1cb56cd620e6c6578e29ad38b5a71361ccd8ba71b1b0d63696b4da26b06b4cd5ac6b426d1cad4d996939c6c5e269ad368ba744d0d666b4d6849ab94d9a35a4b66cac6cd61d5891ad4d72c6a7a9d0ea0dad435a762db446d8db0e6d86e0db4736359ac187334e66395cc8d6d8f383706d33364d69ad19c86d9a760cd656b281d3c83697336361ae8735a68cd8753a370d96c1b2d39686cb5931ce363639b1b0d35ac6c5ad4d268e666cc6cce61b1b32d664d0d5a6cb43b2439b15db0a6ab55cb6521c72cb932d96a669b2d9334640e9d90
  decide +kernel

theorem part_llllllrl : start.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrll part_llllllrlr

theorem part_llllllrrl : start.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ea392b5d356a2a36a7615d38a9ab5395ca9e742bb15a0ae9d456ab54da282
  decide +kernel

theorem part_llllllrrr : start.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b35a366c6cd8359b361b34d9b06c36cda1b5a35b4235a9b34d9b06b6635b3609da8e7510ec71ce38d986d3b0e6751ce3a06e369c1b9397393835a1b34d9b0d9b31b398d6a0d696a6cb64366d34750d69b346ccd8e5a6ad41acd5a1b483a79872d8e674e06dc1ad366c3ab1b969a83986cd8dc6c366c6cd8da60d65b26ad4359b46b359ab06b4e0d6cd86b5a1b4c74c86e635ac3ae5a1e6740e673ac0e9c74c733639c9878bc5c9e2d0f74386e3639b1b0d99b4c81ab3a7560366d8756b506b9a3ccdc0738e7581e3371b26d0d9c6cd8e70e60d5c6bab501b36334d6b19a35b19a6ccd0e56a72b50d66a56b34a6b2b66946ab5356a8039c95b1b9d15374aea940
  decide +kernel

theorem part_llllllrr : start.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllrrl part_llllllrrr

theorem part_llllllr : start.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r (by decide +kernel) part_llllllrl part_llllllrr

theorem part_llllll : start.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l (by decide +kernel) part_lllllll part_llllllr

theorem part_lllllrllll : start.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6e58bc6cd361355b348da968d69698d966a5b329ab1aa6aa2d553594d54
  decide +kernel

theorem part_lllllrlllrl : start.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b5365b24
  decide +kernel

theorem part_lllllrlllrrl : start.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x754eae5a524
  decide +kernel

theorem part_lllllrlllrrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e95d2d35ac5a6b3534d50aad55aaa5294
  decide +kernel

theorem part_lllllrlllrrrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b98cd9b18d5b28d9b19ad31b2b650e56ca5d4cad48
  decide +kernel

theorem part_lllllrlllrrrlrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7a6d0e35ad35a1b1b4d68c3d15b54a399b1ccd87335a986d361ad3699b26ad0d6b23586b355a35a34d65874e2b66a52b55650
  decide +kernel

theorem part_lllllrlllrrrlrlrrlll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b93b1d0f474e86cd0ae669b615cb2d4d9b0a36d7261b35a750ec15ad5b298e8da629b99d26396a3669ab46b1b22b5a69b4a66a9a9aa50e6d1566cd8ab1caacd5560
  decide +kernel

theorem part_lllllrlllrrrlrlrrllr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b36673435a3a6cb9b1a1b1b4cd366a6728d5a355b2a6ad039c79a386b66a3b3350763b8ce43b331e66c60d5a6ad1d54d55a80d734d1b59a1b1b2e71cc732365ccd8d64363599a6cd1ad1ad334ad54d07698e3c93ab47583b36336475b191d9b18eac1ad35a3569ad00f1e1d8738e87334d8e35a5a6a8d6c71acd036a76c46d8dab0dc6d435a1e32d53ca8e71a732d35a51ad51b21acd9a7238d738d91c35a397263746cd8c768e986e8d6989b4acda651b638d52d1b26ab5334d41d9a52d6995a90d99b1ce1cea3586a6b4d9a39c6b3509b334e92e9b11aad4b4d4b66c4d59a5873352d535586b4cb54d58d0
  decide +kernel

theorem part_lllllrlllrrrlrlrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllllrlllrrrlrlrrlll part_lllllrlllrrrlrlrrllr

theorem part_lllllrlllrrrlrlrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x76c3b0dc6c738d6b46e46c1ae6367383d1ceb0e039c738ec1d8e71ad334e580e69bc366c61ba7466874eca374ad036669b31b6370d68d939b61ae61c86ad3972666d321b33399b318d5aa86b54e36a60e66d730dc8f186e38d9cc761d38399d3a366b4306d2f1b6387435b8ccd0d9a7346e9372399cc68e9ba61ad8e06b3a9d19b26e8e206b4f1b45b2368e6669b35a2da46ad0d6ac66b355a8e80
  decide +kernel

theorem part_lllllrlllrrrlrlrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrlllrrrlrlrrll part_lllllrlllrrrlrlrrlr

theorem part_lllllrlllrrrlrlrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e3c7a0d9ce1d3a1cea37035c9e8f0de61cdcc06b63a71d38366d46d8d5ab403c6d1e26e3398ea661e2b5d14d5ca6d4b5a80
  decide +kernel

theorem part_lllllrlllrrrlrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrlllrrrlrlrrl part_lllllrlllrrrlrlrrr

theorem part_lllllrlllrrrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrlllrrrlrlrl part_lllllrlllrrrlrlrr

theorem part_lllllrlllrrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrlllrrrlrll part_lllllrlllrrrlrlr

theorem part_lllllrlllrrrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x73a3e87d41f7c3301e1e2e7476d43e839d9d40d8da78d39c6e19ce370d07b286dca8d78ab65a9072d9076e4e87850d9bd153ca5d58eac2daa20db20e5de4c2be5490
  decide +kernel

theorem part_lllllrlllrrrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrlllrrrlrl part_lllllrlllrrrlrr

theorem part_lllllrlllrrrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_lllllrlllrrrll part_lllllrlllrrrlr

theorem part_lllllrlllrrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7b31e709cd0
  decide +kernel

theorem part_lllllrlllrrr : start.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lllllrlllrrrl part_lllllrlllrrrr

theorem part_lllllrlllrr : start.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lllllrlllrrl part_lllllrlllrrr

theorem part_lllllrlllr : start.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lllllrlllrl part_lllllrlllrr

theorem part_lllllrlll : start.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l (by decide +kernel) part_lllllrllll part_lllllrlllr

theorem part_lllllrllr : start.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6bcc738f439d1e0e7169b6e34359b8d8e6351ae669cc60dce9b606b399ccd86b4d6835acd6380dab46cd2d36b2c0dad1ad386b58075a1b83999b70e3a63961b3a339356356b1b333366c6c61ab535996cc86b5535aa1ad4cd86a86d36cb07aa0
  decide +kernel

theorem part_lllllrll : start.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l (by decide +kernel) part_lllllrlll part_lllllrllr

theorem part_lllllrlrll : start.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b62d99b31365ad2356a6b2b650d59365aa6b1b362d993699c96d8ce486b33560b59b4b19ad6a6384d997326b32d9b191ab4d56a86b25aad52a8d6553569b2d4d5a1ab5986d58e866d4e29ce2d4d7319b88d969a8e65a738e70e3991b6c5a0d99a6a5b3393526cb66365c8ce56cc6a91ab4d686aad4e5a696a8dad033596a9a9472b52b65a96a0
  decide +kernel

theorem part_lllllrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74b653656ca2d9ad1b362d9b13656ca0
  decide +kernel

theorem part_lllllrlrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74cdb1c6d8ec70ec61b4e3a698366c6d63a3699c9ac72d340d9b58c6e66ac0ec9b561d4e86b3a667299a36ac3a9d035a6b5a16c356b351ccb6c4e9cb41ce39c35c70e71cc6b8e1accda6353672cc6d80e669c9ab4d666c0d65acb699b4c6ac86ad6cc0d96e4c6cd68cd986d35a6684d9ce1d1b39c3c8e9d1872c768e36b1c39796235b471cda3878bcb511accd9a98d599ab0d69ad40d56b9906b638f319c8dad1c731d330d69d32d0e6699ca6cd63a36a4d1acd35369934d59a984366cc69ad58db21aa6b4d6634d6ac6d0d1ab546cb34d4b5666935a1ab536274e8cba714d35749b4a65ad3529a8d56a69aac81ad55aa8369d1ad1a6cd8cec4d68d51ab52d95aa42
  decide +kernel

theorem part_lllllrlrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4e70e5a9cb51b8dc39a371b87340e6e57283971cd60d572d95172b6a0e5c9d68ec39b0dd6878e703a9d1cd613a6da6723b348d684735a12
  decide +kernel

theorem part_lllllrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlll part_lllllrlrlrlrllr

theorem part_lllllrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x753a8db68761b6b43c1d2e744e973a20f1d85b638e4e51b98ec34ec71b8e1ad073a36d1cb99ca0dd1bb2d06db4cd3039b7438369b33c6686d6a1cda8e1b6a38e60e9d472db1c7388e5d39ae0e3c7aa1b01b9639733439ce8787370e63711ce3cb1e583723b1b95ca1b361ce20eab51b6c38e4e53958dad4d6a1c6d8e1cb91b6a38e4e501cdae52706ae5371e1a768a3a9accb5a6435a9cacb51b6a0daa71b3806e6731ad1cccd46ccd98d68d99c9a80
  decide +kernel

theorem part_lllllrlrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd98e5c8d969cb0d99b31cb91b3364e5c8365b26ad1b3366365b20
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrlll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce36369b4366c74d86d939c8371c9b46b364c3696d24da9b51a6cc736a36391ab1b34d68e666cd4364d9ab518d9cccd3999aa1b686d5a8e0d969ca1ada4d748d3998d4e6c9a9b354c6b46d49aad33461ad52371c69b70f0d1b5b0d9b83c6dc0dc9a36a6ae713a61d9d4c1a1b4cb9c9b135a5b2d921b8cb52dab51e1cc78e2636a6ada7261b1b8c6da8e31a9cd32e593565aa35aa9a359a3569b44c35cac9aad540
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x733c6d1cc39c763c3a70366ce39c39b06f439c6e1b58e6b41b63a6b500e738786cdb0dc70dc721b39c3b0d9b61b63b06ec3981cdd0e735839c73b8e303731b9986cd9c35ac1b59356b4e4d95a0e706e35e386b671839b54703b1c6e47633721ad8d8d96b0d9a6c6cb581e3c365b39c3b0f1c686cb6731d874cd01bc3c3761e0e71ac6ce39c683c78761d8e8e86b58d6a839c99e329ccce546cb539b1366694d5a9b49aa86acb5668e55ca83969ab5a1cec339c4e6e46e1d2c7368d8d506acd9572a39caae65401b638e6399a3996a36c71e31e38d1d8ce4e50d9cc6d86c738c7333473398dcd1ce683635b1aad5a1b0d5ac6ab591b1ce300
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6dc68db630b9c6e1cd61ce3936b46b9a868e71b98d87373350d81ce39c35c6b839c6c9ad35a366a6cd60d1ce39c7386cd83673356399ab06d806d2db15ad6a35d350d0db16d896cd8af1b31b8c9cd98da6475354daa1aad5881cd8ce6365a366c66cc6d8cd08
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrllr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lllllrlrlrlrlrlrlrllrl part_lllllrlrlrlrlrlrlrllrr

theorem part_lllllrlrlrlrlrlrlrll : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllllrlrlrlrlrlrlrlll part_lllllrlrlrlrlrlrlrllr

theorem part_lllllrlrlrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73b0bce1b66c7331cd8e607636ae6606e719a88ec6b6706d8e6b8d81cee34e43ce1cce731b8c6d8e40db8ce4d1b5a66a039b1b3369873369b41ad49ab4b9969ca68d5b2d30d1ace668e71b1cd8dc369a0d5b26ad690d6aa72adc65ca61b80
  decide +kernel

theorem part_lllllrlrlrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrlrll part_lllllrlrlrlrlrlrlrlr

theorem part_lllllrlrlrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ec3c9dc6b91ce80ea7631d8e6b360dcb4d40e6f306e74740d6c6ce586b4d5ac86d4d572b23706d8dad0dd1c0ec7478cdce1d8e1d8d0db1c6e70ec70ec681d8ce98e7339c1ce67306cce4d68d99c9ac06cf2c6e58375368d5a81b34f1c69d334359acb590d56a6d8e39394d36c71c9ca6a1b356b20dac6d5a1b355aa3700
  decide +kernel

theorem part_lllllrlrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrlrlrl part_lllllrlrlrlrlrlrlrr

theorem part_lllllrlrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrlrll part_lllllrlrlrlrlrlrlr

theorem part_lllllrlrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6e718dce30d6c6e1b34db06da36d40
  decide +kernel

theorem part_lllllrlrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrlrl part_lllllrlrlrlrlrlrr

theorem part_lllllrlrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrlrll part_lllllrlrlrlrlrlr

theorem part_lllllrlrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1bc33b50e7935a8e6731b8d8e6077941b9ac0f51e87386f0de1ce1ce7075a3b0e6c375a1cd81da3ba0e70e766c6e0e734d9b036039b40dcbad0e753e172e478b9b56b941e1ce20787935c80
  decide +kernel

theorem part_lllllrlrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrlrl part_lllllrlrlrlrlrr

theorem part_lllllrlrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrlrll part_lllllrlrlrlrlr

theorem part_lllllrlrlrlrr : start.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1bd1dc2ec833c5d3a3478cd1e35cd0dc371ad86e38738e436c6d6873873a3a70e681acb54ba5b29b2b651d2d4e56a06ea93836db0e2e516aec7469b31a8f2b5488
  decide +kernel

theorem part_lllllrlrlrlr : start.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrlrl part_lllllrlrlrlrr

theorem part_lllllrlrlrl : start.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lllllrlrlrll part_lllllrlrlrlr

theorem part_lllllrlrlrrl : start.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d9365b235a2
  decide +kernel

theorem part_lllllrlrlrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72b78d9b0d6a12e9d1763b0ee361e740f1b6c71ad036c9d8d873a36b40d9ac6ce686b53686cad4d99a67328d95cccd30e60db63879d06cda70e73a0736366c6b4d8e0d9b1b3635a6c6074d63a6b0e9d1ad35a06ccd8d9a734359ab43699a6a732c6ccd34e546b63638d98d4d69b1c6cc72d06b4d6a03cf50a6e2b56ac947db147b362853d1e856d2b535366c56ca6a8a0d5a9ab46ad4d5a10d96cd8d9b0d5a85ab6666a896cd9c39ce0d9cc734366c6cd8d69b186cd8da6b4c0e6a6d474e35a6b035731ad1ad3353658d6c66d31ad1ad235ac0d9969b2d686d5a60e9ecca3d42b556b4a9ad14754e835a66cad3510
  decide +kernel

theorem part_lllllrlrlrrrrl : start.l.l.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b669b0d8f44f586c68d7335a1cd9b3581b8d9b06d6b0dd8370366c6a6b63686b4ce9874b9351cce9c364e66cd630d9b19b41b4a9d3a33535366d636b06b366c1ae98d6cd81d335ab18d9d21ad8e8e9c3a60d999733658e40
  decide +kernel

theorem part_lllllrlrlrrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ecc3ce361ccd99b03d7487c8e9ab640dc77079c6d0ece7035b360366e1b2736367381acd6399b0d64d9ccd86b36606ce6364d9b1b398359b361a6b66c36c06e37439c4d9b1b26ad6356a8e439c74e86cd26b634d5a9ab354681b3634d98d9b2399b31b09e366c3b60d9ad1ab661b5a35a836c6b61ce86d63a39c0dc74ece0763a8e9cc1cdd0d9d63a606b4d9b0d59ad0d5a9b2e4b59a9a1b3836cd86cd6a1b356a3701d38ece1b660d69ac73360d9d3a1b3a66c0db361ad86acd5a69ab4c35a1d4db0d6ad474036c6c6e31b3391cce6399a1d3398d68d61ab4d6635a9ad19acc369cc6ad35a33900
  decide +kernel

theorem part_lllllrlrlrrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrlrlrrrrl part_lllllrlrlrrrrr

theorem part_lllllrlrlrrr : start.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllllrlrlrrrl part_lllllrlrlrrrr

theorem part_lllllrlrlrr : start.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllllrlrlrrl part_lllllrlrlrrr

theorem part_lllllrlrlr : start.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lllllrlrlrl part_lllllrlrlrr

theorem part_lllllrlrl : start.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrlrll part_lllllrlrlr

theorem part_lllllrlrrll : start.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x738d8cd9c6c68d99b8d86b50da6d1b1b3631b1b38db1c35a0e66c5cccc6cd8e71b0d686d8d8d8d9a63366c6b4d86c0d9a6b46ce5a35ac18e6669b2d1b3633663596a86cb4d3666c9ac1aad39c66a6b0d59ab2c1b2e990e69b39c71a1d3674396cd8c6ad35a606b6636a3c9b436c9b1c366cc6d1b64e86cd98d8d703566b4d0d9b19cce631acb9691ad3356cc635a5ab921b2d9363986cd8cd9b18d68d6c66ccd98c6ad64355a99b2d9306ae40d66a9ad1a72e31ad358d35a6c1ada626ad4cd93666c8c6ab535999a6b4a0
  decide +kernel

theorem part_lllllrlrrlr : start.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd935b19ab48da6d435a6c4e71c69b363351b336635ad21b638db18d68d69b0356b4d435b19b2d989ad8cd96cc46ad4d56a86b4d89b3633593665cb48d9b19b3631b3352d99c90d96c9ad1ad35a07436669b358e34c6b4da393565ab49ad51a235a666b4cc5ab33524
  decide +kernel

theorem part_lllllrlrrl : start.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllrlrrll part_lllllrlrrlr

theorem part_lllllrlrrrl : start.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1be2379b1b6075b3636603793e5035ec70ee368e6c0ee370e6c1f0cd9b472d91b8d680db35a36472b6561e2d9b1b31ac3699b3346ccd3580f1747c70f3341cbaa40f8cec3b61c37479c3c06e33b346e7186b9b1b6079c7346e39c0f1bc1bc1b6c366d0e71b0dc6cd86cc0f334e71b078cf87b0371b1a6d38c6cdb0da70e7460366c6ab646d3633663566cc86d365a81d98ea3671b638d6c83cd8dc1ae6c69b21d9b1b3437b06736370d98dc6c681d4d5aa36b46cb4d95a800f59a3ad239da0d359a1ccb96c99b26cb64cd906d395ab66c40
  decide +kernel
