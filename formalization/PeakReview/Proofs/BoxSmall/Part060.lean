module

public import PeakReview.Proofs.BoxSmall.Part059

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7451 leaves, numbered 465114 through 472564 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8cdc63719b30db1ba741c7366b4d4386d374e838e6d870399b1b5636361b36369a6c1ad356a6b4c6c6c35a6cd8cd80dab1ad35a35a6b40d99cc6ccd1b68cd98d99b3073638d9c3671b0da6d1b86cd8738d8d6c07366b4d680dc66cc6ccd9873638e6c70e671b381b36399c366c6ce0d69b3361ad8d9b01b635a6a6b4d681b334d93666c73383671c6c9ad8e3b1c0e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad35a366726cce43666cc6ccd986ccdb463666d8c0db60d69ad1cb4e5a1b334e668dc66cc6ccd81b835a6b4733939721b33663666cc3666cc6ccd981b6c1ab535a6a356a7338d90dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6d9ad35a0e36d5870db35a6b41c6db0e0dab51cb4e5a366731b33981b1cd69ad1cb939720e1b63969cb46cce6366720d8e6b4d4e5a6b41c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d98b3a58d635b1c789d8e3b11cb346b4d68e5a72d0d9b1b346cd6366c06b4d8d9ab1b396072ce58d356a6b4d46acf1835b4da0763a3a4e9748d3666cc6ccd86ccd98d66cc1cd639b0eb4780d666cb365c8e5c9cb9036699acd8d9359b1b383c67886b5b1b3406bc598d72ce58d0da9d6983a79669874eb00d66b9b0ec3b13b361d1d88ecc59d2c0d666ccd9b1ad0f3836cd8743572ce58d8766875a63a0e9d1d274b07a59b1ac0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x75a6c33a4eb31748e966c3566cb646cb39721b6c1b368dc1ad8d6c36d8366c1b38e4d71c723a71c9d2e436ac6b4d4d69ad035b1ac735b03672c6cd1b63566ac1b339b01b34cd9d318d99b4da0d5acc79c0d5d33b131ad6c6b41ad98ecd00d99ad8e3b1c35b1d876383b1c749d8ba40d69b1b36370d6c35b1c369a6d35a1d86b9c3b035ac761d89d8e8e906b9672c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ec38e4f1723a59b0f19cc73361da38e70dc71ce06b4d68db60d9b0d9a6d8760d9cb1ad1b563566ac1ae6c1b3369ad0ec03599b2e4d9c723b1c72762e40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e2f61c397b0e0d78b39635a1d61d6627966c6b0e8ecc4399cc78ce61d8e39c3b1c7381cb4d4e66c73360d9c6c6ce1b3638d6c7039ad5a835b1b3961b6c0d59b2e472ce5c86dab506cd8db40e71b1ce3878e370e71c1b370ec3b1c356cd8761d8e06cd69a8d69ad1b339399a072ce58e59b0db1ab356a06cb9371c723c5c9d8b0dab51ad353969ad035a6c6d35b0039c6b46cb64e5cce0d9b8761ad8e1b339b0ec35b1e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38dc70f16f0e0d5cb39639672c1d9a1da6b0e86b97272e472cd83b30eb4d8740e5a6b47334e6721cd9ab50e36c70e6b61c6ce0d9ad351ad353666c6c86e1b4d68d86cd8d9cb0d8e6c6c039c6cd1b536a3666c73386ce363671c0371c789e38f11e62ce961ad35a399c9ccd0e6c71b386ce361b368d8d9b0dc6c6b806b4d8d9ab1b2e4e5c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad8e59b0db3560d9b60d9b1b5a1ad839672c6b46d58d5a9b38d906ccd9b41accda6cd83b80d666acd9639672e41d9b06b5a6b43b06ccd97278e391cb93b160ed360ece58d68740e5c9cb91b8ce63667306db0e3718db466cc36ad46b4d4e5a6a1b1d35a386d8d9ab0d8e71c03b1c72762e474b3a586b4d4e669cb43666c6ce1b38d8d9c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8db0db0d6c78366735a1d86b6c3b035b368761d89d6c6b43a3b310e5a6b47339399c86e33663666cc39ad871b3873638d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cce4e5c8dc66cc6e339839b56a1c6da31b6c38dc61b35a6b435a6b472e4e5c83636c6ad4d69ad070d6ad46b4d68e5c9cb41b1b63566ac380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b9b0ec3b1c35b361d87623cc5d27662e90e5c9cb46ccd98d99b306e33663666c369b1b1b38738e36700d9a6c6acd5a8d9726ce3903b1674b1ad1cb4d4d99b1b360d99b1b26ce38d71c06b35b1b3603ad35a1d1d989d9b1b0e8ecc47662ce961cdb0e36639b1c6cc366ac6cd586c736361b4da36367035b1b1b1b361b33635b072ce58d366c3667360da6731ad806b4d399c6c9b38e3647638e4ec71c81d2cd8d63671b1b3386e3635c366c706cd8f0ec70d731d876380d72ce58e59b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ab5365b38371b1ae1b36386cd8db0d6c35b1e039ab535a6b40dc72ce586d9ab503566cb6478e393b1c721cd5a9ad35a06d35a36b6039738e1e38dc706d34da6b43b0d738760d99ad8d9b07706d9b0e81b35a6b4399c9cce46e33663719b301b3639674b0db1ad3536669b20738e39371c7383b1c749d8ba4366b4d472d3968d99cc6ccd80d69b1b6366cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6e66c73361ce38e71b80db56a0ecdc87a0d9e3398e6730ec71ce1e38e701b6c1b65c9b2e437039ce3c3b1e1b83761e1d8ec3701cd69ad1cb93972079726e436ad4d5ad01b3b878738763c39c1e70f360e760eb46d6c1b80dad35a397272e40de38e4f1c7886d5a9ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x73b93720f60e9bc5e278b907b039d9c1ec1cf2e4e583d80d99b9c6cd0ec3ad344f335a1d1d988ecc5d2758b075a6c1e9674b1ad0e86bb361c76627668e3a474b3a583acc3b34d8740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ce9d1d3a0e39ab535a6b41c39d3a3a741c7356a6b4d6838366b4d6874e89b1b35a6b4399c9cb91b33663666cc0dc1b35a6b43a74763b03635ab51cb939723666cc6ccd981b80d69ad35a35b31ad983ac761d63b0361ad35a6b46b98d6c1d8ec3c46c1ad359b31acd987663b3066cc35a6b358d9ac3ac7583c536680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad3599ad8e66c35a6b60d69ad61d3b03d160d69aba761d3874e8c60d69ae9ad874e87a3d061d35e8ccc0
  decide +kernel
