module

public import PeakReview.Proofs.MixZ25.Part0006

/-! Mixed root zero, proposed leaf ranks 23070152 through 23092050. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlrlllrlllrrlrrrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8f1c73b035b1ccec60d9b1b361ce369c3b19b4e03b466cd8d674738366c733b180d9cc6b3686cd8d67306b61b38e99a39c73341cd9cc36b60d9b1b36706cd8d9b380359ad46b386cd6366b06b46d368d96d09bb2790dcc36d3a86f260d68d6ac6b1ad8d572c1c1d8e8dd86d0e9bc3839c6b61ce39c0e65cc9e70f3835b1e701aec6763a073670dd8366d98da83b1e1bb073a8e74036731b3986ce366c1b34da3666d86b5b0359acec35c0dc71b3986e8e371c00
  decide +kernel

theorem part_llrrrlrlllrlllrrlrrrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e339c366ec36e0399d8c73b0e780d9a6cd8738e6399ce039b3a61d6c1cce6366e360d9b1cec39c0359b1ce1b398d6a741ad86ce635cc35a6cd06b63c6730da74ce60d9b386d9c1b36366ce00e5b26f11b1ad939d2372741b46d36369b509bc98e8dd938760e8e5729b1b2b658d611d8e8dac6d0ec71b8e8399b1ce35a0e71ce1ce39c1cb5b0ecd8399c6b60732d98f3879c1ad8ec0738dc366d3839b3c1b86cdb2700d9cc6ce61acd61b398db0d96b61b43669d1b2db0db03671b46ce35a00
  decide +kernel

theorem part_llrrrlrlllrlllrrlrrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrrrlrlllrlllrrlrrrlrl part_llrrrlrlllrlllrrlrrrlrr

theorem part_llrrrlrlllrlllrrlrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrrrlrlllrlllrrlrrrll part_llrrrlrlllrlllrrlrrrlr

theorem part_llrrrlrlllrlllrrlrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8b669b361b0d9a6cd86ce39c39c6ce0735ac0d96cd89b358b66c73361b40da5b3589b36399b1ce360f06cb69365b336688366b19b3636c35a1b36366c39c6ce1d3670369acd9a06b4b66c70d99b345b398d9cc35ac06cd8cd99b346359b31ce398d9c7381b68365ad89ad8b66c73361b00e66c6cce60dce1d86b9c70f21b63a35ccd87641ab99a0
  decide +kernel

theorem part_llrrrlrlllrlllrrlrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrrrlrlllrlllrrlrrrl part_llrrrlrlllrlllrrlrrrr

theorem part_llrrrlrlllrlllrrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrrrlrlllrlllrrlrrl part_llrrrlrlllrlllrrlrrr

theorem part_llrrrlrlllrlllrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrrrlrlllrlllrrlrl part_llrrrlrlllrlllrrlrr

theorem part_llrrrlrlllrlllrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.l (by decide +kernel) part_llrrrlrlllrlllrrll part_llrrrlrlllrlllrrlr

theorem part_llrrrlrlllrlllrrrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ec761d66b0ecd36c06ce33666b4766c06cda3666cd83671b36360f1d99b341b5b4075a3b3983b361ad6c6cd3c03b31d8766c3b6381ad8cd99b4766b003d9b1ad83b38dc7839b380f33761e70369e63cc3b1d9c03999aeb1d6c00e6c786cd366c1e66c733981b4e8d9b1ad8d86ec370de86e0d69ae61cf38376003671b336686b5b0738dc39730d6c6b986b661b3366076c71ae61b8e36c780ee374366ec0d9e46ec37039c73d06e3790d9bb0035cce399cc1cb66c6d61ccd9c1bd8370e6ac6d800ece3b861e5ba1d06b66c6cd86ce3670dad80ece70d9d8f30dd80d731ae9d6c00766c6c3ad8d9e0e6c0ecd8d68dd1ce39c1e74039c71b33668799cc733981ad3366c6cd83b8dc39bc1b5839c6e1b3636c000
  decide +kernel

theorem part_llrrrlrlllrlllrrrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x76763b0ecc771c0798ecd83b31d9b03cc761d9c3ce3700738d9d3a3b1e403e4bb33b8475ba1e40dec47598771b0ece70d9cd8366c0ecd35a39d8ec1e7400f2672e9ec4759c00
  decide +kernel

theorem part_llrrrlrlllrlllrrrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlrlllrlllrrrlll part_llrrrlrlllrlllrrrllr

theorem part_llrrrlrlllrlllrrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d3c8ed6876bc40f4f20f31d8771c3b36076731b360f33636c70d9b1b8e01ccf18f31d9c1e670f38d8035d670f21d1ec9c3ae70dac0dd30eb4d8e73a1d83666ce1b4dc39b601d758c791ccdb1c3676300f199d670ed8db60d9b03a76cc7400
  decide +kernel

theorem part_llrrrlrlllrlllrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrrrlrlllrlllrrrll part_llrrrlrlllrlllrrrlr

theorem part_llrrrlrlllrlllrrrrllll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8e635b1b3835b30e5ce398d9c7380d69b3872d6b06cd8e56a6c3761b1b8da1cec370df06c03c669b38e61b478e359b341ae6366396c6ce60d6cc3b1c74e398da71e38036c71b68da1b46cd3635b1b0da1cba638ec7479c3b0741b98ec359cce0e6e361dc1b8e36c39b1b86b980d66d1b46ce636ce0d99cce00d9b1b61b3366c1db1c78e1b38dc701d38d6b1b1ad635a1d8ec3760e7a1be0356b91d8ece0f1d6c006ce398d9b1b38356cc396cd399b035a6b61cb5a1b3366c1cb71b46e386ec370e761b801e38dc399cc35b1ad1ae60da71b63686d1b3636366c733835b03973368dc71b41e3366b86d61b36706cdd8366c3a746f0d807638d66b0db8786e38da36b1c6b9800
  decide +kernel

theorem part_llrrrlrlllrlllrrrrlllr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x793c8ea79c1d9c4ed8e340f98f380
  decide +kernel

theorem part_llrrrlrlllrlllrrrrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrrrlrlllrlllrrrrllll part_llrrrlrlllrlllrrrrlllr

theorem part_llrrrlrlllrlllrrrrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce8e71d3a83d3cc0d6c71a9b3399a368d6cd606b35ac66ce06ccd9cc70db236b8e1d073363c39c6c6b61d69b340d6999b33668e35ad80d6c71b3636872d73186b5ad60ec80
  decide +kernel

theorem part_llrrrlrlllrlllrrrrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrrrlrlllrlllrrrrlll part_llrrrlrlllrlllrrrrllr

theorem part_llrrrlrlllrlllrrrrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x798b96b6363668e674ec1ce3707399ce01f3173a1b3cc3761c1cce66e8f3801ad8d68d99b343b8d8dc78371b87363700e9c6ec3ce0f87a0d9d8ecd8376039e46ec3b381aceb8767078ecd8006cb5b0cf1c6e1ad86b4d8e0f36370d738369cd87336701dd1e86e37701b38e75c1bc06b8dd1ba0d9b1d3cc39d7001e33c71b46e38dcc0ec66b35e0e6c366ce0d9bb06cd7074e3786c00765dc23ae63a0ecd8d8771b86d8db06e8d9b40799ba3cc1ad3c9e4770f3806e3366e8e00ea6ce3666cc3c1d9b47361b8d83b4e3674f3039c6b03cd8dc35cc371b87363701dd1bc86cdd81b3a375c1bc0738f47a0dd1bc86cdd8000
  decide +kernel

theorem part_llrrrlrlllrlllrrrrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x79c2d6cd61d66d06b666cd83b38dc70dc6ce01b3368ed0e6c6c6cd61e669cce601b3366c366c6cd8366c6c6cd8d6c0ed1e671ce3681ae5ad601d98f30ecc79b1e03b361d9c1d66cd0f3398e7300ecd8766c1ccd6c3671acd681d5c3b38e3983c799c7336800
  decide +kernel

theorem part_llrrrlrlllrlllrrrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrrrlrlllrlllrrrrlrl part_llrrrlrlllrlllrrrrlrr

theorem part_llrrrlrlllrlllrrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrrrlrlllrlllrrrrll part_llrrrlrlllrlllrrrrlr

theorem part_llrrrlrlllrlllrrrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7a742d71ce1ccd9ac36731ae606b2d8d9a746d1b4da06b4cec3669cd86b46b59ad03966b58ce5b40771ac3ccdb0e67035b61cb671b3a035c6ce87335b0d9d1b981b2d8d66c6c6b36c00f93a174cd9b0d71bc361b366c0ed68f0366c6d86b3661ccd9c367381e33672e4735c80d71b1ad86cd986bc71e386ce3d1c0768e8e99e631cce7606bb13cc673a01ccd39c6c35ac399b34d9b0369b1d35a1ae61b3639e30d9b1cec37800eb4e99b0d6b981e472d71b986b37303b68f01b33666cc3746c7d1c1ad8dc6e03ad3a678c369ae980dc6c6cd86b3661ce3b0e66ce06b5a3c8e9731cd9b06ba4e673a000
  decide +kernel

theorem part_llrrrlrlllrlllrrrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7a7274ec4758db1c3b3361cd9c3b01d98ed383b31e738780d6c766c1b3366b0f3363a7300798ece0f27671b03726f11d8f1c3b31cec3c00fa32eb4d9cc35ad81e43b38dcf20d6c1f2706cb666e0e761bb0771e81b3639c6e03ad36798c3974ba600f4c67a4bb31ba760ee07b89c00
  decide +kernel

theorem part_llrrrlrlllrlllrrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrrrlrlllrlllrrrrrl part_llrrrlrlllrlllrrrrrr

theorem part_llrrrlrlllrlllrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrrrlrlllrlllrrrrl part_llrrrlrlllrlllrrrrr

theorem part_llrrrlrlllrlllrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrrrlrlllrlllrrrl part_llrrrlrlllrlllrrrr

theorem part_llrrrlrlllrlllrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrrrlrlllrlllrrl part_llrrrlrlllrlllrrr

theorem part_llrrrlrlllrlllr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrrrlrlllrlllrl part_llrrrlrlllrlllrr

theorem part_llrrrlrlllrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrrrlrlllrllll part_llrrrlrlllrlllr

theorem part_llrrrlrlllrllrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d69b0e35b1ae6139ab5a2366cc5a75b10d66c6b46b8d8d66c1b1acd68d9c6d360da1b35a6b446cd8d669ac38d6c6b984e6b35a20
  decide +kernel

theorem part_llrrrlrlllrllrlrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74bb4da2759ac4794dad3620e6c73ccd1e71b38078db81f90e1d38e70d68ecd8783cc8e71ce1c75b0c75b10d71b1b361dc783b41d4738e70da3b3618ecd880ee386736cd861d2ecc61b5b136c8ecd89b66c41b54eb6399b079ad80db29ad366d0d6c60db1e6723acd9b01b563b4d9b06e6d00dd66b41b9c5ad81ed3839b59ac035cc5a791b2d31ce39c33b463ad88d9b19a700
  decide +kernel

theorem part_llrrrlrlllrllrlrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1bce13c9dc6c30dbb3843b3589d691d66d13b3620eca7671e30eb8d9c06e53ad367306ed01cf29d720db29d9b1b3c0ed366c01f383766b039bad3a01cce70bb44f2369698e71ce1b1d9b0c7711cb9c2f13c80eb61b5cc31ab6369b1a874db8d863b1b5b0c1d33b49d06d4d9ce1e1b58c3a6da3360db29ba6b60da781b94d9ae1b1e8c0db38ba1cb946e56cd60d5ad8b80d569b2d33540
  decide +kernel

theorem part_llrrrlrlllrllrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrrrlrlllrllrlrll part_llrrrlrlllrllrlrlr

theorem part_llrrrlrlllrllrlrrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x763b47878f06b361acd683cce61d68766c3ad1dc0738ed1da0798eb983ad876730ecd80dc793ad01b2b98d9b19b0d5a736334356cd8c6b4e3986b66366c71b30366c69b38c6e3633661b334d371b868d9b1b1a6d370c06d9b0da6398d69c6e31ccc3ad1b61e38766c369c3c6836cd86b4d876c386b9398e6c635a6e1cc1d4db60eb61f03b361ad39c1d9b0e0359a9ab51b34d98d66a1ad3668d6b0d69b346b4d9a00
  decide +kernel

theorem part_llrrrlrlllrllrlrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8f61db078f606d361ce36a740dcc71b9c386ad98da678c365738c7363360dacc6e36986b6698dc7303671a66cd9b3831b4d8cd9d861ab64dad1b60d669b35b0d01cb93b61b1e30e71d8c39731d98dc3ae61ec0738ec6e03669ac6cd3586cd8f19a399a6cc1ad8e6d19c8d69b3435b1b366c336c61ab63b19a00
  decide +kernel

theorem part_llrrrlrlllrllrlrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlllrllrlrrll part_llrrrlrlllrllrlrrlr

theorem part_llrrrlrlllrllrlrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b363cd1d1e68e1ce8e986b9836cd86b6386e6c3a61b36635a6e1cc1d9b0dce0eb61dc0d9cc766c369c06e65c3b4d6c1ad37036b26b98d9b439b1c0db5b0799b30ecda06bc3b6366c1ad39b006b3968da8d5a6e3346b4e5a0e66726b46cd8cd98e667206e334d4d5a35a71cc6c9ce334d4366c66c73347334d986b98e63718dc6c366d19cc6e3340d6b4c6d3635ac6d00
  decide +kernel

theorem part_llrrrlrlllrllrlrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363b3661e687a6c3cd81d94e8e9d0738e703ac76c1da3c1d668db360ecd8781d8ceb37076606ece0eb91d9cc0dad6c1d99b383cd6c03a71d9c3ae4e6c01cad399b0d69ccd0d95b31b63361cad8db19b0366b466cf0c6ce33661ad8d9b0cd9cd686366d19b3301b8d8e63699b1a3b1c7386d8e6398369b8c766b83e06cd8d3663e1c1e4e3b47a0db31b4c79b43c03569ad1ad358d66a1ad35a35a8d69e3346b4d600
  decide +kernel

theorem part_llrrrlrlllrllrlrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrrrlrlllrllrlrrrl part_llrrrlrlllrllrlrrrr

theorem part_llrrrlrlllrllrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrrrlrlllrllrlrrl part_llrrrlrlllrllrlrrr

theorem part_llrrrlrlllrllrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrrrlrlllrllrlrl part_llrrrlrlllrllrlrr

theorem part_llrrrlrlllrllrl : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrrrlrlllrllrll part_llrrrlrlllrllrlr

theorem part_llrrrlrlllrllrr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e96f30c6b437706c6d9b0e8d5b86cd8d836cd86b61b32d9c366c6c0f319bb0d6b41b670e8d761ccd8074bca6d9a46ea0357399b360ce9b33870f319ad9c307a7983e63b0f31d700de9d0366d1b3386cb9366c7078cd6c4da6d21b66c36c356b86cd8d836d1b386d9366c700e96ec31e46d6c4db236a6d6403d272d9d1ba37606cd981d986ce3a66d98c6b91bac35ad836e61b38e70371d1bac35b600ecda8d80e9d1d4f21b2d938d9726365b271b2d93826bc98d569b2e4cd511ce8d8d96e31c7362db1386b66c638d5b3631d070ea791ce86cd8b6938da5c98d996cd8c71b362db13820
  decide +kernel

theorem part_llrrrlrlllrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlrlllrllrl part_llrrrlrlllrllrr

theorem part_llrrrlrlllrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrrlrlllrlll part_llrrrlrlllrllr

theorem part_llrrrlrlllrlrllll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8ce63729b67436cd80e65b1d8cd676034dae91f286b3636730d9b1b3b181eb470378a7c70cd6ce8e7061bc65f1c306cce6c2bad835b15cb0d6c56d2e46e713a0db1d86766c1b362bb06cd8ad6c5a35ca7501e56ce27633b18794d66c676301e70cf463c71dc1e61b362e70f380d7670c6b71ce0ce65ce1e603959b1b4ad35872e63975303b36359b0d6c6cd600
  decide +kernel

theorem part_llrrrlrlllrlrlllr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1da3d0d9ac6cacd878cd6365761cac0f73238369e633c61cd79c306ce636730d9d8c6ce60769ad86d680f2679c6d831e38d9d1b3a0f239b1b61cdc1e701caf318db3639b0678e39d1b3a0f301b4ae536a70e566d9383695b4a6ce1ad2b637389c0766c6cd61b3a2d8f466b01ccd9b0cd98e7473a1d19b64d43b3619b631b8db0d6c3365b27603666cd0e99d8a74cf3190f471b363966366c6cb3600
  decide +kernel

theorem part_llrrrlrlllrlrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_llrrrlrlllrlrllll part_llrrrlrlllrlrlllr

theorem part_llrrrlrlllrlrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7974e9ce2dc6e10dcf3180eed460
  decide +kernel

theorem part_llrrrlrlllrlrll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_llrrrlrlllrlrlll part_llrrrlrlllrlrllr

theorem part_llrrrlrlllrlrlrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d8db3835b2d83a72d91ba0d716c6e7072b5b072d8d5b360e72d80d9a6ccd839731cce60f3866d8c738d6c336a61ccbc98ecd866d9b0c1b36369b06d38d9738c6d90d9b38761ab9c636a03671cc6e536371c1ad61b1b633760e9cb1b83699ac6b63b0dd80d9a6cd835cc6b980e6d91b86e8e1d365b236d0e7646e06b4d9a1ad4d6a1b2e718e66b436c9b8f0da0eb49b3639b09e4e67384356b4d6879c1b2d9399ad81cb66c4db1b61b43b2738e74380d9b1b360db271b3670ec346d938d9b38761a07334e6730da3639d91b86e8e1b4ecd837439d91b06cd61cb535a80
  decide +kernel

theorem part_llrrrlrlllrlrlrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce5b2370dd91c36c6cb66c1b6c1cdb2370359b3435a9ad0e71ad19b53879c3353b273887670cdb18dc6e1b466d939701b34d9b06d938dce27436a71ae64e80e669b3398719cd370de270db1d86e1ce71370366b0d6a6b90371c731bb238d9c1ad61b89d93669cd870dd88e6cd626d0e5ae26d8f0da1d939c6e1c1d93666cd137688359b343b19d93874cf3861ab5a06ad68ad9c731bc8e3661ad873a20
  decide +kernel

theorem part_llrrrlrlllrlrlrll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrrrlrlllrlrlrlll part_llrrrlrlllrlrlrllr

theorem part_llrrrlrlllrlrlrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d3671d8f06cda7039cccd720eec711c366b98e86ce986e9c5cce43b40e66cd878b9c6ce06cd8e71b36073371c399b36839b1ab58d9b41cd9cc06b3636786e0d9c6b635835cd872d6c6d381b38da71b3601db1e0cd6e8dc1c39c5b8ec346cd8d9cc6d8371c359b46d3686ec37600e65ce38c72e761b3b03c8ec71ad8da741db1e006b66c368d9ce1d878e0d9b386d86b399c36b0396cd879c1b363b381b8ec39c39c738369cc6cdb1d07369ce01b38dc39c366c6ce0ec71b4e61cbd381ce38e5b39800
  decide +kernel

theorem part_llrrrlrlllrlrlrlrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cbc4d7383b1d69ad0763b36039ccdc70e66ce80d96c6cd62d9c1b696c1b35a5b360dcb41b2d8d9b1c6ce0d5ad2d8396c6b62d9b06d97300dca79b1b60cecd8e6c1e607c716e3b0e41ccb6731b60f30d9b16cda1b71e03667345b4e8d9b078e36761cec06b62e66c366c5b358d7300db63b06738b69c3cc1ccdc2d9ac6ce60e5b636c0d9ac66d361b2d731b6003b19bb0e1b3731d0738e4dca71e381ce2d98ecd876c781d8ecda0366b8da39c39c78ec03696c6d9d06d96c1cb4d9b1738d836cb41ae2d8dd38395b60da5cc6ce2d69b41cd6973800
  decide +kernel

theorem part_llrrrlrlllrlrlrlrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8dc760e66ce0e66cd878ce71ae06b639c6cd80e71c9b391b3636e38359cb680dce276c78335b8dc18739c5e70c0d731c6d9b0e1d8cdac70738b99c8e5b361e706b63b380d6a79c336700
  decide +kernel

theorem part_llrrrlrlllrlrlrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlrlllrlrlrlrrl part_llrrrlrlllrlrlrlrrr

theorem part_llrrrlrlllrlrlrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlllrlrlrlrl part_llrrrlrlllrlrlrlrr

theorem part_llrrrlrlllrlrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrrrlrlllrlrlrll part_llrrrlrlllrlrlrlr

theorem part_llrrrlrlllrlrlrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb53696c8bb1d1b63b06c738e708d69b2d16d363b1b42d7310db25b26e64b6c917398db0e6b4e1ce60da3a71d3846cb64d96c8bb1b61b98ec1b1ce39c20
  decide +kernel

theorem part_llrrrlrlllrlrlrrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x767931d9c3376306d8f266e71c80e8d69d1ce8e70798b7319d8f21b53b3839d81d33698dce1e46d8ece00769b986db00d9c6da335ab5b036c69aad96ccc0eb866ed1e701b6335b5b0079d46e0733d18d6c3a7474e83738e7077072d9372e0da6d90d9726b5b11b35b20de1eb41b4dae06b364dcce0d726b5b100d6b4746bc9b18e715d6c2c36e70c6abb386c600
  decide +kernel

theorem part_llrrrlrlllrlrlrrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b3a3b3866d6c61d3634d5b8b99b01e6337630dad19ad71d803b8f035c9af461ae474e39d079c73838da9e86cda86d93b388d9b641b670f3836c6d9c0d6c9e5b41b4db201e8cda6ba711b4db6300d74c746ec760f381ad8d8d9c4d5cb5b10d9b1b1ad89ab5b20db1a9ab596ce381acd8d993656b6901f24e8ea76473b2074bd8639e1d43d19eb0c371cc3a9c73a1d8e8ec798399d8ec0738e70e9749cbb181acdb48d6d0d66c6d835b26d9b11b36c86cb35b235b00e5e4c73b3867670f3806e4e6bc981b2bad14e5728d5d9c389b2bb4500
  decide +kernel

theorem part_llrrrlrlllrlrlrrr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrrlrlllrlrlrrrl part_llrrrlrlllrlrlrrrr

theorem part_llrrrlrlllrlrlrr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlrlllrlrlrrl part_llrrrlrlllrlrlrrr

theorem part_llrrrlrlllrlrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlllrlrlrl part_llrrrlrlllrlrlrr

theorem part_llrrrlrlllrlrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlrlllrlrll part_llrrrlrlllrlrlr

theorem part_llrrrlrlllrlrrlll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x75d384f0dcc9b36c33b1d06e9c5b3630636746cd869ad66b43ce0768f0e671b38d83b366c366cd80dad87686cd87669b386d366c01b68ec33671cd868f19b398d9cc1db1d81da3c3666cc3b358d9ac01d76388f41cb666cc3b63b03b1c6766c6cd80ec7866d3b0e7831ad365a3639b1cda0d5ad19b4da3036b4d9a1e7078b66b0ed8ec078cb9e1b68635a6b46c6b4e36741ad4d8d9cc03763b0b666d861e5763b080
  decide +kernel

theorem part_llrrrlrlllrlrrllr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b94db1b619b36639c0dd8e3366d860cd9d8678c759ac6d8ec0f196d9b01ccb6718eb61c6da3ce01c8f19b363673076c760768ec366cc3b36366c06d6c3b4335a761b3b06365a9b2d91d3874e68ec6d81ad3568d8d9b274d9806b66c6cd83e383b1c6ccd9b076c7603b4716ce70dad831acd68d9a6b4366c6d86d3b0359ad1b1ce639b006ec745b636c23caec76106f14da761b619cb66c6cd60e0dd8e2da761b860d9b1cd8675a6b41b3662b96d06cd366c2d8e6c6d86b60d6c56cd366c21b63b0d9b0eb4db0399cd16766c0d9b1b3616c763b0d66cc1acd62ce6c6d8603ae744ec678c3729b336c33b8600
  decide +kernel

theorem part_llrrrlrlllrlrrll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrrrlrlllrlrrlll part_llrrrlrlllrlrrllr

theorem part_llrrrlrlllrlrrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrlllrlrrl : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrrrlrlllrlrrll part_llrrrlrlllrlrrlr

theorem part_llrrrlrlllrlrrrlllll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b39c3b0d5ce361b6435cc761ccd69b60d9ce039c6a6e538e60d9cc6d8768f06d3636c7606d8ec359ad0f19b36366c0e71b47638d9c6cd80763c339c72399b347336706b4ec366cd81ad35b0d71b46cd9c01b4ad9b316c36b4b0d6b49e4764e0d6b167339b0b61cad9b161b2cd66cc5b0db4b00
  decide +kernel

theorem part_llrrrlrlllrlrrrllllr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d8da366ce1b39c0e71ad8db0369c6cd86ce63c3671b3606cd8db1b46cd603671b63b06cda741b335b0d9c7361ce366c0d9b46cd6367300e56b62d86d94764e3a61b4b359b316c35ad2c356b4b61b96036b61da19b366c3ac3475a38d9c6ce1ad36703b5a3b40eb8761ccda399cc1b66b4735a01abb1c4d6c6d61b4d9b0731b36366c35c6cd836b61da01b34d9b0b9c36c761b33670366b16c6cd8e6c2e60d66cc5ce1b36359b0b69b41ad2d3666cd17380d9b1b36173878cd9b1b3606ccd9a2e70db1d86b36606cd366c2d9b4359b1ad3619b4da0d6b17386cd8d9b0b9c00
  decide +kernel

theorem part_llrrrlrlllrlrrrllll : start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrrrlrlllrlrrrlllll part_llrrrlrlllrlrrrllllr
