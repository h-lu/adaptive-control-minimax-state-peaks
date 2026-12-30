module

public import PeakReview.Proofs.MixM4.Part0010

/-! Mixed root 4, leaves 215299 through 234950 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrrrrrllrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x78d8f1c39c6c3971b346d366c0d9b5a1b0d9b8d86cdc6c1b3635cc366c73b00e71ce1b3639c1b5a39c73341b6361ba36730d6c6cd86d8d7300e74669e3639c3b361dc072b94d6a399b383596d1b38b6c1d365b0db469b60359ac6ccda706b2d698d6c6cd601ce38e746366c73876363c7603569ab46ce2e4dc66e306d8d66ad06ce6399ce0d9b1b38dc6c00d999ae26d68da346e3636636c7361b63b80da6b5a1b81b371b0dc366e136731b39c1ad8e760d71b3b006f1c4e5b89b4db07365b0ec6cb6c07363b3341ab664d9b608d76c3b0f1e0f1e1ce81b62d93b1c9d8c3a72763473663a6cc0d5a6ccb946ae33999b8d868366d8e1ae66c1b8d8e6c6d8366c6b58d73000
  decide +kernel

theorem part_lllllrrrlrrrrrrllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrrrrrl part_lllllrrrlrrrrrrllrrrrrr

theorem part_lllllrrrlrrrrrrllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrrrrl part_lllllrrrlrrrrrrllrrrrr

theorem part_lllllrrrlrrrrrrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrrrl part_lllllrrrlrrrrrrllrrrr

theorem part_lllllrrrlrrrrrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrllrrl part_lllllrrrlrrrrrrllrrr

theorem part_lllllrrrlrrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrllrl part_lllllrrrlrrrrrrllrr

theorem part_lllllrrrlrrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlll part_lllllrrrlrrrrrrllr

theorem part_lllllrrrlrrrrrrlrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e8aea5d91d4ba1f30dd06cd8e9d035c9ad1ad35a1ad35a359a83a674e1b361e4b3963a971d2c359a9acd40e71974ba3a5c3b61b0d9b1d3a06b35359a8d9b06cd8d68d5a9acd46acd5a03e68db0dd4374474b4da369b0d5c9ad1ae4d6835a6c7334ea66c371ce807d1b1d98ec1d3a30d66b1b360da66ad356a366b00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b730dd83761e0d8dd1b1e386c3ad3687661d5b1ab50ecda06c7666b43b360eb356875ac0d83b1d1b63b074ce9879c3c39c35b38e61ba1d98e0f31672c7662e3a580e71ce19ce39c31ce39c339c73861b358d6c39c6c74e361ab5359a80d66731b875b1b0ed606cd8768ec37436706da6c6b4b66c0dcce5a0ec71d9b0eb0738ed1d80d636b5a6c1db30735a3b1d0d9ce06b074cecc74366c3ad386e1d386d99b0dd43b1c1d2cd63ac5c72c0738d6c70d8e674e86c3ae1c6ce70e19e8e366c70c366c6b4738d8e9c6c356a6b3500
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76663b34d8334ea6ce35d3a0759a3671ae701d69c766c3b03a9ad34ed1d80759a763c0ea5d983b3635a1ae6cc03d1b1d3a1d3a31d98d9c760ecd86ec0e9aeb07593740ea6e8764ba1d6c3c03d9b1b30dccd8d983750dd447ae6c1d6c1d693b3341d663b0c0
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrllllrl part_lllllrrrlrrrrrrlrllllrr

theorem part_lllllrrrlrrrrrrlrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrlllll part_lllllrrrlrrrrrrlrllllr

theorem part_lllllrrrlrrrrrrlrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7b31d8668d9b1b361ab3a674c359b3603cd398d986b4d86b66c6b40e99b1b274b3a58f1b0e69b06cd8d635a66b46b4d80d9b1a6d335b0d9b06cd363656c6ce0766c6cc36cd8d980
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrllll part_lllllrrrlrrrrrrlrlllr

theorem part_lllllrrrlrrrrrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x78ad7475a135726b46b46b48dc73a1b1acd623b256b4dc366c39c355a6d35a10
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1f3264eaf61d86c3657b1b0e703b29d99a0ea7661835b26ae66c19b36335a93699ab5360752ecd135a5b26cb5a6c0752db23e81d9b0ec3ad134ec66c74c9355aa6c6cec26cb3658d8e676109b33b1c3669e38363b34766c1c3b347686c7a30ecd8766c1d97323b2d90766c6d1ab64d6a06c73398ec9a74c3ac747563ac0c768cec4f3369b0363669b27363b1c183ad38746d9b1b43b3074ce986b66c6b60dd6983ad8d86e8359b36366c1adb34d81ad9a6b437580d99aa6ccd586cce54d9c6cad400
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x753b330cbb26ae5b21db1a79d084ecd986e6c1ba87a276663b3660da6c74cd9b1ad81b38e66d8db00dccd98dd38ec760766c0d9a6b66c6cd8036ec87652d6cd8d81ae9356d6c38036cb646e5b36366c06b86cd3b139b1d9b0eb40d87a38d5a61da9b1a33b2d91d8768989b4b64d6cd835b16c9ccda6c0e7439726e1b4b69356b6411d6cda0eb9c0d399da3b07b3068f647a1a6cce63d0d0f4da361d9c19d6a3ad0eb47a0f4e360c76663b3433b19c9e66c1835b1d86b5636c1e4e3b31d06bb1c3760dce1b83666cd6361bad8e06b66c6b437980e999e4b1b9338ecc5c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrllrlrl part_lllllrrrlrrrrrrlrllrlrr

theorem part_lllllrrrlrrrrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrllrll part_lllllrrrlrrrrrrlrllrlr

theorem part_lllllrrrlrrrrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738ed31d83a761c3b25ad9876668b5b363606f690ea5d69c06e8b9d0f380d9b1cc6ce7076668ed83d0d36c761ad8ec0e975271d38ec740395bb237660ed1ae60e9d86e81d3a32dd1cb87b0e1ce3b1d80356ce26ccb66c731cd81d4f4e8e340
  decide +kernel

theorem part_lllllrrrlrrrrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrllrl part_lllllrrrlrrrrrrlrllrr

theorem part_lllllrrrlrrrrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrlll part_lllllrrrlrrrrrrlrllr

theorem part_lllllrrrlrrrrrrlrlrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b8d9b638369c7339839acd9686cd69b39039b1b0d9b3586b3366c1b6b4366b35a06d360e9b1ce1cd8e9d06e8cd7235cc66b98c399b1b3a606b4d86cd8e68d9a6c35c9d1e2e86b4e8e5c0d9b03566b351ab3561b39c33a365ce27606cd6366c36c59ab5a381acd4e59a8d5a6ad435b1d86b5636c1b1cce9c1ce8b9d1366c0d59ab1b361ce3b1c335b0e5a72d1ad00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cd6b4366cd9a0dc6dad036636d1cd6b078db41c8d5b1ad1d9b0d98d6e1872dc35c3a6cc74d074e8ece1748db89d1b6b43376181cd8d874e35c6b435c6b1b360d9d4e874e8d789d03670366ac6cd5a1b6335b1986d8db0e5d2872cd4eb459cb0e59a9d2cd60db1c6b4d8db0735cc1b638d99ad46b60e8d9d8e03566ad46acd5a1b36c70dd0e6763867600
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrlrllll part_lllllrrrlrrrrrrlrlrlllr

theorem part_lllllrrrlrrrrrrlrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad3a63998d9b361b36366c0d9b1b835b1ad1b356366ad0366b46b4d86cd8d9b341b4d86d8d8d9b1b360356e363c6c3b1b1d3a06acd58d9b06b636356a6ad46b35607332d9b1ce1ad3a60d9b1b0da66cd6366c0356cd8e63661b3635b06d33566ac6cd81b32d66c6cd8366c3666cd8d9b01b3363a6719b330e5b3635b03b36346cd86b66c6d00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrlrlll part_lllllrrrlrrrrrrlrlrllr

theorem part_lllllrrrlrrrrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3b30cb96b4d8e6636c6ce706cd8d9b01d998d9cd1b4e61b35cc369b39806cbb8761dad83b607b0dc3c9d980e9d871a763c3ae1d83b1b1ec3d801abc6c78d86d3740d999b38d9ce0d9b1e3603d3cc327b1cc6e8680
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrlrll part_lllllrrrlrrrrrrlrlrlr

theorem part_lllllrrrlrrrrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b635a9ad8359ac39d13998d9b36686b68d9b63606dad0e6b35a06e383a6cc72d6c1dc668e9cd8e7806b8eb41b64d99c9a89ada358d1b2dc356c3a9cce70798d9b80e9761d8bb075cc3740dc9e46b730e4db61c86b5399cc365c9ccc6cd39c37180dad1ad35a1b80d5ad346d61b389ad64d9ab50db1c6ad9381b2e4d8e5c99ae70c6b4ec0e59d2c367334736d04e5a69b9c33b139872ce58f259d2c1b638e71b1b360e9b36c703674672d35b8361b369d800da6c6ce741b361b5a26d331b363a760d8d6b1d344d66686ad69a3635a7135a6c6b4d86d1cb693620
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce32d9b1d8d873639d80d69ab51ab4d686cd720e66d8ec1b3986ad4e59ac3599ad360399ce86e26cd8e9b0d9b1f0d81b5a35a6b439b41b358d9b0d66b351ab359a80f6635b60dd43d11cba35d0dd1b8366c73839996cc9ad51ccd8d6c36666ac6ccd581ab4e3a746d3a01aeb61b875b18ed81d8ec3c0d69c6b4e1accd660d9cc6b472cd4e966b0d9a6cd00f389b3346cd8b56a4766c74e86e30d9b1ac35a66ad356a366c06cd8d8e59b1366c6cd874e8cce99d383659b3600
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrlrrll part_lllllrrrlrrrrrrlrlrrlr

theorem part_lllllrrrlrrrrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce678f069b3635d3670366d8eb601e668cdd8ec3a676381e5ce180f3898
  decide +kernel

theorem part_lllllrrrlrrrrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrlrrl part_lllllrrrlrrrrrrlrlrrr

theorem part_lllllrrrlrrrrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrlrl part_lllllrrrlrrrrrrlrlrr

theorem part_lllllrrrlrrrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrll part_lllllrrrlrrrrrrlrlr

theorem part_lllllrrrlrrrrrrlrrllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7366c6cc763b03a9bb036cd8d686ae6cc0d5d6366c1accf18764eccc0d6cc6d19b4d9b0db3606b66368ce6d1b0766d0e7473b036b646e3701b2b666ce0cd9b1b46cd8d66c0d99a6ccd9866d3366c6cd80f26cd8d68eb1d60765a39b31d3a00ecc5c9b3635a2d9b11d62e4d9b1ad16cd8872e4d9c5a39726cd8b40e66c6d86cd3635b076c3a35b661d81b8d8e636b46b87360d6b4d686f076386d66b0dd83b1b00eb45d8762e1d9b0ed81d6c363ad361b6c06d38b68e65b0d9b61b386cd8e0d669ad16ccdad06cd8b5b0759b0d9b836b4701acd68d66b4356a6ad41acd98e99d8c366c73361ce363a71b00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x73362db836716d83b36866b399ce06adb0b5ce80d6d85ae706b70bb07937660ea5d980d5b8c6b91cd8d8b6c6d30d9973906e38b6c72395ce4366b46cd85b38d9b0e66738d0736362dce1b38035ab474e35721cdad03669e38e706e363a71b0738d8e6d1c73836c71cc6b39c7383760dce1c0395b1ac6ccda2db43665e06ce2ec3570eb17478b81d3a35726b435c9d1b38bb4635e301b358dc1b3668d66b0d731b61b34ed1c7300
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrllllll part_lllllrrrlrrrrrrlrrlllllr

theorem part_lllllrrrlrrrrrrlrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ace356c6b0e56d86b46e362da6d0d9c5ce0399b3874e8e569ad039b51b0e6b61b5a359b4c1b8e6b581b8e0f1c9b3474e8768db361b83b46ce0ece1da701ab4d5a36c6c727391b6c34d9c681ae35a70e6c1b36398dc71ab1d9c39a0d9b1ccd8e719a8369ad1b80d9cc6b366c1b4cd731ad81ad8d9b0d7381b3399b0e6c6c6d8d8e60d9cc7386e38e6c7836672cd80d9b1b33661b4cd6c6b600
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlllll part_lllllrrrlrrrrrrlrrllllr

theorem part_lllllrrrlrrrrrrlrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d8e3b31e703cc6dc1e83566b1cdb1c39cc1d8b8f170ece3707366c0356b46ad3568736b40d9b638733a61acd9b0d99ce3603669e38738e9d07339a68d66b1d35c39c07363706b635a366c6cd980d5dc3ce0e760eccd986b9b3061ad8b8d63966b0e59ac78d836716a6ad46d8e366c781b362d4d68d6c761acd8ec01ce2bb1a7636c1db0f0e9d80d69ad1ad35a1ab5356a1b38d9b1cce9803d15e66c3a5c3b3635a1ae60db586b61d3a81ad35a35a6d0d666b306ce635a39c6c74e361ab4d5a81d3a334e59ac78e1e363b1d80d9b1b360d69b1acd98d9ac07b331d99a19a366731b3a741ad33b1c6da3a0d71ac6b3580edb0db0e743a7186cd8d9b0d9b3a61ad6c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrllll part_lllllrrrlrrrrrrlrrlllr

theorem part_lllllrrrlrrrrrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6bb198b5e38dc3b1d86366c6cd1cb8d63b87601d968d69b1e38e706b35a359b1b3601b9c674ec30d738e70e71c06e2bcd370739706d9b1ad8357366c06bc6cd836678e0ed2766680e9d871e27970e6c3b36c1d9b03b361cd706d9b1ad835cd9b003e29eb476c19ba880
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlll part_lllllrrrlrrrrrrlrrllr

theorem part_lllllrrrlrrrrrrlrrlrllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d6c3666b4d8369c6d0d9b1b361b3366c1acd8d9b03666cd8d9b06b66c6b41b334d9b1b360d6cd8d6c036c6d366c1cda3c3781b6d0e5c1ad8d9b1b360d9b31b61b5b039b4d686ce3c06b4da36731b33660d9b1ad6c6cd80d9b36366c1bb80d66c6cd8d9b06cd8d68d9b34d981b3669b343667600
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b334ee361ce360d9c731ec3ccd80ed31d99b20ecd8e4766c6cc1e8356cd8d9b06ce35b1cce61ad8d9b01b3364d6cc34d6c6ce61b36366c074d9b1b361d68ecd80eb474d9b0ed1d9b007671b30d9b1ccd8d3671e386b636c35b1ad803b36367069b398d6399ce1b8d8f1c03ad35a3d2e4733c60753666c9e668f33003b361d9b075b0eb35819da6d1b360c6b4d68d69cb90ba7474e8475a3a3b361d9b033b3366c18d69b1ad35a16ccd3a7421e3ad0de833b8e135a6b4736173a3708ead4756b076a3b50679c6c26b4d68d9b0ba7473840
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllllll part_lllllrrrlrrrrrrlrrlrlllllr

theorem part_lllllrrrlrrrrrrlrrlrllllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd8e674c366c6cd8738d8e71b0366c6b46cd8d66cc0d9b1d33986ce3663671b306cd358d9b1b36035b19b34d9a361ccd9b1b3606cd8e366c6c6c3666cd8d9b00da6b61b363706b6359ad0dc3674e06d8da6ce60e6b61e1b701b34d98d9b1b38366c6b4d86cd86cd9b1b03669b36399cc1acd9a36b436cd6806e3b0e71d835b0e6c6d84d9c6ce1acd9c1ce3670dad839d1d80d9d1b31b361ccdb09b3363671b0e9c731b587336c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7b1d8763b03d3a360ee4d8f2741e6b4731da3b00ec7473837638ec74366c359cc738d3c701ce39c0d9b1ad873398f19e8c1b346cd8d9b0ecd87660d9b039c6c6d875a6d874ec0ee81d38e46d5ccf1c3a674e039c7381ad33b86c6c3536669e9c639c6c1b303ad365a1d99b31b337181d6c3b41ce31b66b1b34e6686d366b0367073398eb46c39c730ceb31d69b0758eb3068759c69ce8d83ad0ead44ecce663666cc365cc9cb903568ec71cc74c9d98f30ecb1d606c0
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllllrll part_lllllrrrlrrrrrrlrrlrllllrlr

theorem part_lllllrrrlrrrrrrlrrlrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c6c6ce0d5ce3639c6c0dd43a9d99a18eccd1ad98d8d99a6ce6366c06d99b30da70d9b1ccd86ce639c78e01d69b2771b0e60e6ce3663cce61e9c6c01d4ee1c6c75a6d08eccd1e9d0e3b18dd38f1c1d5a6d00d95e326b4f9c31e300
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllllrl part_lllllrrrlrrrrrrlrrlrllllrr

theorem part_lllllrrrlrrrrrrlrrlrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlllll part_lllllrrrlrrrrrrlrrlrllllr

theorem part_lllllrrrlrrrrrrlrrlrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9b0cd9b636c0d66d85b39c0ec9b36366c3b387746e01e668ce66b635b00eb19ccdb1b607668cd6d3681da6766c366c0ea6ccd3ad87600dc716e70dc706ccb6c721b36366c3cc6d9b03738d9b0d7380d6c6c5b70e6d1c06cd9b0db0b5b1b361d33a60e6c6c5b636c39730366c6d1ce39c399ce06de1b873b0dd06d3a35e386d01b3636636730cd9b31b361ad8e359ccd003c97474ec3742e71c479c70bca3b1d874e85ce3621ae568e5c738f0b6640e71b86ae673837a0ee1b81b6368d6a399b0d9b1b386cce36586d38d9a81ce70f0f1c35cc6ce366c1cb741ce6d0dc0d9d3a1bb06d8e1b8e3670dc6c6dc36c0d69c6b39c6ce03a71ad8d6c1bce800
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce70e7473836c73839c731b8d8e6d86ec06e36371b0dce1adc701ccdb1ae60db1ad878f40366c6cd874e3946d8d68e672c1ab5368d9b0d9d3a1d6c1b2c366c6cd86cd8ec35a5c039c6ce1adb06ce9d0de06cd8d9b38371b8399b991a6ba366c0da6b986cd8d9b06e38e73680733936738359b3683673a1b1b626b98d6c35ac6dc0793337463b19b273366c00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d998e5b35b1ae603b39867335b1b6036cd8d68f38dc1ce3c701d4d9b1b31d9ce0f339c00db36398eb61d81d4d9b1b31d730eb9806bb1c6c395e71b0d9b00d9b386c5b358d9b30db19cc1b358d8b5d3a1cdb0d81b363663b1b1cc3ce37079c7381d9b0ed0366c6ce1d6c39c6c1ad9b1acf1c1b4d9ac01b3634d9b1b4336e1b1cc9b35b0e99b40d7326caec71cc1d9c74ec0f383ad84d733b1d8399d3a0d5b346b9c003cdb0dc19dc709d69b43b360ee1d69d033b5a1d66c1e3b5a061d6c6cd873a0d3b635b0e741c3b361d9875a6b43ac19d9b0eb60ead68759b03074b93a7865cf0e23a745e8e33d1e86e0c0
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlllrrl part_lllllrrrlrrrrrrlrrlrlllrrr

theorem part_lllllrrrlrrrrrrlrrlrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrrrrrlrrlrlllrl part_lllllrrrlrrrrrrlrrlrlllrr

theorem part_lllllrrrlrrrrrrlrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllll part_lllllrrrlrrrrrrlrrlrlllr

theorem part_lllllrrrlrrrrrrlrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x73c3970ed6c1e6c0eccd98f1d81cd9c6cd873c06d9b1ad0d5d3660356c6ad1d8d9c371cc1ad3a2e6d1b5b0369c5b8d83b1cec39d81b5a371b803a669b8e2e711e6cd8760d3b68e18ec75873b0673a370c1acd58f25c9b8e2d9c40d99b4d86d35b0d8dc6c3666cd1b61b3606cce66c39b1b1b68e5c39b00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e5b27383acd98dc0dad35a1ae6cc0d99a76639c6c1b33663b361d9c07663b33640d9b58771c1cadc6c1ce6b61ba0ec6e3606d99b30e5b4d6369b36035a6d1a6d35b0d6c6cd80e6cd8d9b0eb1d9b01d3a6cd8763ad800e75b06f06ce1f18e46cd68db0ce746e1a1d9b0f339c0eb61d66c0e746e0dad8d9b0e6cd81ce360d9b1b361ad399cc1b31d4ec8e9d983660732d399728f1d6c1bc1c9ec631b35a36c339d1b860369ad86c6e361b36366c36c369ad86c1b36366c371b3660da6cd86d9b0366c6cd86b98d9c7306cd8d9a366cd807363636d1cb87360e73686da38f06e3961b63671b360d6cd8746da0e73687638e00
  decide +kernel

theorem part_lllllrrrlrrrrrrlrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrrrrlrrlrllrll part_lllllrrrlrrrrrrlrrlrllrlr
