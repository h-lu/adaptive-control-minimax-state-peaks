module

public import PeakReview.Proofs.MixM1.Part0050

/-! Mixed root 1, leaves 1001597 through 1021184 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrlllrrllrlrl : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b9c4db2366b635b06e9d04d7389ad91b2d6c6b6135b4da20d6c6b61b36366c366c6cd81b636c3599acd9b016cd8d9b0d9b1b360d9b1a9b36364366cd1b366c1b4d9b1a826b58d6cc2d69b361acd9b04db1b616cd9b0d6cd08d9b1b361b36366c1b36364d9b1ce21b366c366cd8366c6c9b3636410
  decide +kernel

theorem part_rlrrllrlllrrllrlrr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2d6c6b6135d3a23a745b3366c3666cd82738b66cd86cd9b04365ad8d6c26ba7446d8ec2d9b1b361b36366c139c5b366c366cd820d9b1b361b36366c16cd8d9b0d9b1b3609b366c366cd82d9b1b361b36366c11b36366c366c6cd8366c7326cd8db26d0366c6cd86cd8d9b06cd8d9366c6c826cd8d9b0d9a6cd82d9b1b361b36366c1366cd86cd9b05b36366c3669b3608d9b1b361b36366c1b4da373a26dc436a6c6bb1d84dd3b081b36366c366c6cd8366c6d8db09b3636e1b70410
  decide +kernel

theorem part_rlrrllrlllrrllrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrlllrrllrlrl part_rlrrllrlllrrllrlrr

theorem part_rlrrllrlllrrllrl : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_rlrrllrlllrrllrll part_rlrrllrlllrrllrlr

theorem part_rlrrllrlllrrllrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ec760dd3b03b1d86b4d9b0d9b1b36074ec366b46b4d9b00dd8ec1bb1d81d8dce0d9b1b361b36366c0ec761b34d9b0d9b1b3600ea35a6cd86cd8d9b06cd8d366c686cd68d69b360d9b36341adce1b9c137636c21b36366c366c6cd8366c6a6cd8d9b03669b361b36366c1b3634d9b1a836d46cdb1b0d9b70db026e37386b6c6c104db1b61b35b1ad60d9cd81b70db8371b3668d9b3606cd6b1b35a016b4d6b0d666b4c3a6d1b360dd3b09b9c4366cd1b366c1b34cd9b186b58d9ad0d699b34c1bb1d84dd8ec208
  decide +kernel

theorem part_rlrrllrlllrrllrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ada6d84d73a239d1ad6359ad06cda6b604d6d8db09ae9d11d3a2d99b361b3366c139c5b35a366cd820d6b1b35a1ad3668d9a6cd81b4d6c359ad305acd9a3669b360d9a69b363435ac6b35a1b3669826ccd9b0e66cd8366c6cd86cd8d9b0366b46cd9b06cd3366c6cd80b66c6cd86cd8d9b06cd8d9366c6c86cd366c366c6cd8366c69b36350435b26d1b7436c26b64db236b4d6c1ba7411cda366b60d9cd82da6b61b35987368d9b04d69ad86b35a35a6cd06d368d66b305b35a35a6cd0d699b363435b1b3586cd820
  decide +kernel

theorem part_rlrrllrlllrrllrr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_rlrrllrlllrrllrrl part_rlrrllrlllrrllrrr

theorem part_rlrrllrlllrrllr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_rlrrllrlllrrllrl part_rlrrllrlllrrllrr

theorem part_rlrrllrlllrrll : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l (by decide +kernel) part_rlrrllrlllrrlll part_rlrrllrlllrrllr

theorem part_rlrrllrlllrrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3668d9b30da6c6d3686d36369b40d6c6b61b36369b4366c6d3680d9b1b4da1b4d8da6d06e7436c2db635ad06e9b4135d3a26b646cd9b361b366c0dad8d6c086cd8d366c68e65b636c2732dd3a1b7040d9b31b3661b4d8da6d0da6c6d93681ad8d6c366c6d3686cd8da6d01b4d8da6d0da6c6d36835d3a26b711b366cd86cd9b036b6635b3026ba76135ce239c6cd9b0d9b3606cd6cc6b6604366c6d3686cd8da6d0732dd3a1b9c135b26d1bb1d83738202
  decide +kernel

theorem part_rlrrllrlllrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l (by decide +kernel) part_rlrrllrlllrrll part_rlrrllrlllrrlr

theorem part_rlrrllrlllrrrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllrrrlrlllll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d4
  decide +kernel

theorem part_rlrrllrlllrrrlrllllrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e370da3d47389cd90ec6da1b4756b0e66d0f1ce8e0367476373826e3b1d8474e3399b361b636139c5b366c366cd821b366c36cd86d874366b61b9c36cd830e666cd8f0c78e33671b361b636c10366c6d93721b3636e26d906ba761373a2366b66c35b3606cd9ad9b018e747637309aec7611d3b0cd9b361ce366c139c5b366c366cd82035d1b9c3c26bb1d846cdc36c6e1ccda6c0d61b5b0f198d9b46d9b0db08e66cd8e6c1b341e38d99b30db61b6c1b363366c60d63999b33661b3366e06a36c6d86cccd99b306cd1b33371c36681b37386dc0e6e6373a0366c6b1cb358d9b0366b66c35b3606cd9ad9b01b3366366c39d81b366cd86d8371b366c366cd80e9b1cd86e36706d336c6cd8366e01acb669a80
  decide +kernel

theorem part_rlrrllrlllrrrlrllllrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8da6d0d9b1b64dc837389b6473b1b9839ce09aec761373a2366b66c35b3606cd66b66c068366c6cd86cd8da6d06d9372373b06e704dce26d91bb1d8373820db636c1b6cd81b34d4d9b1b341b3b1b9c0e737303786f035b6c3c1b37386d9c06d8db0d9b0d9cc6cd80d5ad306e70f63c0d666cd350dcec1b9c1b361bb1d8373b0366e706cd86c1d40
  decide +kernel

theorem part_rlrrllrlllrrrlrllllr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_rlrrllrlllrrrlrllllrl part_rlrrllrlllrrrlrllllrr

theorem part_rlrrllrlllrrrlrllll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_rlrrllrlllrrrlrlllll part_rlrrllrlllrrrlrllllr

theorem part_rlrrllrlllrrrlrlllr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ec70f3836cd86d9b06cd86d9b0db360d9b03cc761b36366c37386e706cd80d9b1b361b36366c1b36369b4369b1b64dc81b36366c366c6cd8366c6d361b36369b403cc761b670dce0d9b0dcf306e706cd8d9b0d81d8ec37386e706cd86e70dce0d9b01b366c36366c36cd86d9b06cd8369b47364db21b4da3c6b86e640d9b1b361b66c36366c1b3636c9b4366c6dc4db200d5b30
  decide +kernel

theorem part_rlrrllrlllrrrlrlll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_rlrrllrlllrrrlrllll part_rlrrllrlllrrrlrlllr

theorem part_rlrrllrlllrrrlrllrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b564
  decide +kernel

theorem part_rlrrllrlllrrrlrllrlrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x799b31cd83b34d366c6c0f339b41d56ccd03b363366c1d9b076699b3630eb603719b370766c7383ad36366c6c076663b33660ecd8766c03b363366c61d9b0766c3ad81d9b0e39c1d99b30ecd83b366c61d9b03b361c766c3c03acd686cda8768d9d0756ccc35d0db478e3075a6b43b34d99b03ad86b5ac0ecccd9b1875b0766cc35ad806b5b0db16399ad1b366c36c239ac78ccd9b1b3610ecd875b06b66c36c661e38e6b00ecd871d9b0e1d9b07666cd83b0ecd81d9b0ecd83b361d9b01d6c38d746d8c8e9b343b361c75b0e1d9b035b326cd1d68766c3b3600
  decide +kernel

theorem part_rlrrllrlllrrrlrllrlrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d6c8dc3d1c8f51a9ce643b34e71ac1d6b3075cc35d07596cd30ed0eb591ae037478a6b8db61e11cce65cd8c8766c3d0d6b61e2e0eb61c730369b46e7136c876a364f1c8dd1cc9ae7441b2ec6e704d763b08e9c6cd9b0e6c1ce3666cc18d9d1ad9b0db09b2dce1b66c11cce7839b1b86d8cdb1b03580eacd96366c369b2c6cd81ad9a6a6cd8d9a06dce0dd0e59b1ac6cb3658d9b0366c6d8ce673607333666cc3b1dc06b6c63996cc1acb669a80
  decide +kernel

theorem part_rlrrllrlllrrrlrllrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_rlrrllrlllrrrlrllrlrl part_rlrrllrlllrrrlrllrlrr

theorem part_rlrrllrlllrrrlrllrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_rlrrllrlllrrrlrllrll part_rlrrllrlllrrrlrllrlr

theorem part_rlrrllrlllrrrlrllrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd3699b0
  decide +kernel

theorem part_rlrrllrlllrrrlrllrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6de38f1e03b983c71b36339b078f0d9c6738c1d8ecd0ec75a81cce6c67339b0366731b3366c035b9d837381b763b079d01d3a39c6738c39c6ce718366c3a71ce339c61cce719b306f0d80e67386cd8d9b06ce9873366c361e668ead0ece61d6cc0ece61d6875b0ed03b347666b41d9b0ecd806cd8d9b0e71b361b1b360ed1e86d475a38f46a1d6a3ad60e70ecd875b0768e00
  decide +kernel

theorem part_rlrrllrlllrrrlrllrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cdacd86d9c0d9b73879c0dce03ce1e706cd9b1873d0d9b076339879c3cc366c66cd8c3d1e1b363366c60ee1d6a1e3d00d9b9c37381adce1b9c0738d9b0e71b360d9b0ec761b361ce366c1b360366c78cd86ccd8d9b0d8f1e1b07a3368f19b50ead99a1ea1da3875b0f43d181b36366c366c6cd8369b46d936c878d37239a9b9900
  decide +kernel

theorem part_rlrrllrlllrrrlrllrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_rlrrllrlllrrrlrllrrrl part_rlrrllrlllrrrlrllrrrr

theorem part_rlrrllrlllrrrlrllrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_rlrrllrlllrrrlrllrrl part_rlrrllrlllrrrlrllrrr

theorem part_rlrrllrlllrrrlrllr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_rlrrllrlllrrrlrllrl part_rlrrllrlllrrrlrllrr

theorem part_rlrrllrlllrrrlrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_rlrrllrlllrrrlrlll part_rlrrllrlllrrrlrllr

theorem part_rlrrllrlllrrrlrlrlll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6b5b361d9c135b9c3ce086cd8dd9b0ec26ec76104d9b1b361b36366c16cd8dd8ec26e9d10d9b1bb1c4dca08d9b1ba744dce21b36374e26e641b2d6cd86b66c1356e6373823b1d8738d9b0d9c6cd81cf0e719ce366c06365b366c36cd826b5b361d9b046e70dce0b66c6cd86cd8d9b04ed1e85b36366c366c6cd8206cd8db26d4366c6d936835d8ec26ec7611ce3666cd9b0371b336609adce1e704dd8ec23b1d8738d9b0e71b360738d99ce30604
  decide +kernel

theorem part_rlrrllrlllrrrlrlrllr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b726d1ae744dce21b53635d8ec26e9d841366c6cd86cd8d9b05b3636c9b90d9b1b9c4db208d9b1b4da1b3636c9b641b9c4db239d8db0739c135d8ec26b9d11b35b361ad9b0366b35b36021b36369b0d9b1b4da0db26e46e70dce09b9c4db239cec1b9c104
  decide +kernel

theorem part_rlrrllrlllrrrlrlrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlllrrrlrlrlll part_rlrrllrlllrrrlrlrllr

theorem part_rlrrllrlllrrrlrlrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7636c2d9b1b361b36366c139c5b366c366cd82366cd86cd9b05b36366c366c6cd826b6635b30b66c6cd86cd8d9b0436c6d85b36366c366c6cd8274e8b66cd86cd9b046ccd9b0e66cd82d9b1b361b36366c1366cc6cd9b05b36366c366c6cd820
  decide +kernel

theorem part_rlrrllrlllrrrlrlrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_rlrrllrlllrrrlrlrll part_rlrrllrlllrrrlrlrlr

theorem part_rlrrllrlllrrrlrlrrlll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e64dce235d8c9ad6cd87610da9b64738de320f19ad86cd8e70c76c3d0cd9b1b361b36366c11ace7163a6c6d866cd8d9b0d9b08766c38f19b46cd8e6c239c6b366c580db26d46b7386e704de70f3821b64da8d6e70f09bce1e610763b0b66c6cd86cd8d9b04e7173366c39c6cd82366cd86cd9b06cd8d9b0d9b1b3606db0e6d8366c66cd8d9b01a8ec785b36366c39c6cd8278e2e71b361b366c11d8db0db0cd9b1b361b3613a6cd8735b05b36366c366c6cd8202
  decide +kernel

theorem part_rlrrllrlllrrrlrlrrllr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8dce26d90d9b1b9936c82dd9b0ec26f31d8479c3d0b66c6cd86cd8d9b04f4785b36366c39c6cd821bb1c4dd323c716d8d8db09e3c2d9b361b366c104d9b1b4d86cd8da6c16ec713728e9c5ce366c366cd82732d9b361ad9b0436a6c74e2d6cd86d9b04e56d9b0ecd8208
  decide +kernel

theorem part_rlrrllrlllrrrlrlrrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_rlrrllrlllrrrlrlrrlll part_rlrrllrlllrrrlrlrrllr

theorem part_rlrrllrlllrrrlrlrrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3636c9b50d9b1b64da82d763b09ba7611ce8b66cd86cd9b04dc5ad9b0d9b36086b73879c13763b08ec7616cd8d9b0d9b1b3609ce2d9b361ce366c104d9b1b4d86cd8da6c16e7136c8d96e6373826bb1d84374e89b9c46cb66cd86cd9b04d96d9c35b3608236c9b646bb1d84d74ec21b9c4db235b6c3c26bb1e7041ce2d9b361b366c1365b66c35b3608ec7a1b36366c366c6cd81e3b4366c66cd8d9b018ec71d1ce366c36c6c2738b66cd86cd9b046d8f0cd9b1b36136d86db05b36366c366c6cd8206d368dce26d90da9b46ec761374e88365b98dce09aec7611d3a3666cd9b039c6ccd9826e2d9b361b366c1365b670d6cd823b1d86cd8d9b0d9b1b36078ed0d9b19b36366c0604
  decide +kernel

theorem part_rlrrllrlllrrrlrlrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_rlrrllrlllrrrlrlrrll part_rlrrllrlllrrrlrlrrlr

theorem part_rlrrllrlllrrrlrlrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0d9b9c360b66c6cd86cd8d9b04d6cc6b6616cd8d9b0d9b1b3608d9b361b1b361b366c3738366c16cd8db26d0d9b1b64da09b36366c37386c6cd82d9b1b4d86cd8da6c10e66cd87337386e7016cd8d9b0d9b1b3609ad98d9b630b66c6cd86cd8d9b046cd9b0d8d9b0e66cd86cd9b06cd82d9b1b64da86cd8da6d4137386c6cd86e70db0d9b05b36369b0d9b1b4d820
  decide +kernel

theorem part_rlrrllrlllrrrlrlrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_rlrrllrlllrrrlrlrrl part_rlrrllrlllrrrlrlrrr

theorem part_rlrrllrlllrrrlrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_rlrrllrlllrrrlrlrl part_rlrrllrlllrrrlrlrr

theorem part_rlrrllrlllrrrlrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_rlrrllrlllrrrlrll part_rlrrllrlllrrrlrlr

theorem part_rlrrllrlllrrrlrrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce8d9b361ce366c0dc6cd9b0d9b36039c6cd86cd8d9b06cd8d9b0d9b1b3606cd9b0e71b360d9b19b36303a761d8f0d9b0db1b61b36074e8e71b361d8f0d9b01b36366c37386e706cd8366c6cd86cd8d9b03671b361b36366c1b36366c366c6cd803a8d9b1b361b36366c1b36364d9b1ce21b36366c366c6cd835b26cd8d9073a3a8d9b361ce366c13716cd9b0d9b36086cd8d9b0d9b1b360d9b1b636c26d368dce26dc40d9b1b361b36366c1b3639c4d9b1b636c20ec761aad9a686d8db0d9b0db1b61ce8d9b0e71b3603a1d3b0d6b239c6cd86e3c366cd86c104
  decide +kernel

theorem part_rlrrllrlllrrrlrrlrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b4d8369b46e70dce09b64db23763b06e7604366c6cd86cd8d9b06cd8db1b61369b46e70dce083ce1ec1acb669a1b9d0dce0d9b0dcce7073366c360e8763b0d6b236c6d86cd86d8db0d9b04366c6d36878cd8f1a6d906e7136c8d5b9c3c272ec79843c7326e7446bc5365ad9b0db081b36369b0d9b1b4da0db26e46ec760dce09b9c4db239d8f306e76041e8cda6c6b1ad93723659b0376386e7074d686ab669a0f8e1db81b34d369b1ac1bb1d8373b0366c37386ec76078e366c366c6cd80daa02
  decide +kernel

theorem part_rlrrllrlllrrrlrrlrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e70dd8f037386e706cd86e70dce0d9b03b1e706cd8d9b0dce1b1b360366c6cd86cd8d9b06cd8d9b0d9b1b4da06cd8d9b0d9b1b360d9b1a9b36366c036d8ec1bce1dc06ce6c39cd8366c366b3586cd9ac1b3606ec70f63b037386e706cd86cd9b0dcd8366c0738d9b0d8d9b0e761b361ce366c1b360d9b1b4da1ccd8d9b40d9b1b361b36366c1b36369b0d9b1b4da00d6b30
  decide +kernel

theorem part_rlrrllrlllrrrlrrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_rlrrllrlllrrrlrrlrl part_rlrrllrlllrrrlrrlrr

theorem part_rlrrllrlllrrrlrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_rlrrllrlllrrrlrrll part_rlrrllrlllrrrlrrlr

theorem part_rlrrllrlllrrrlrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74e8b666cd86ccd9b04d96cd68d9b3608d9b346cd9b06cd8d9b0d9b1b3606b635b0d69b361b36366c04e9d16ccd9b0d99b3609ce2d9b361b366c11b366c366cd8366c6cd86cd8d9b035b31ad986cd8d9b0d9b1b3602366c6cd86cd8d9b06cd8d9b0d9b1b3606b4d9b0d9b1b360d9b1a6cd8d416cd8d9b0d9b1b360d9b1b26cd8e710d9b1b361b36366c1ad9356c826cd8d9b0d9b1b360d9b1b4d86cd8dc9b40d9b1b361b36366c1b36364d9b1b3602d9b1b361b36366c1b4d8db1b613726d1b9c373821b36366c366c6cd8365ce26d3636c6d8410
  decide +kernel

theorem part_rlrrllrlllrrrlrrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b93686cd8db26d904d9b1b361b36366c16cd8d9b0d9b1b4d82366c6cd86cd8da6c1b4da37386dc136c9b646ec760dce086cd8d9b0d9b1b360d9b1b636c26d368db86dc104d9b1b4d86cd8da6d05b64dc8d763b09ae74436e26d91b2dcc6e704d763b0826cd8d9b0d9b1b360b66c6d936c86e4da35ce89b9c411b3636c9b4369b46dc4db20d74e89b9c46cdce1b66c0d9b3609cbb1d84d763b08e71b366c366cd81ce3666cd9b010d9b1b4da1b3636c9b41b64db237386e704d74e89b9c46cd9b670366cd8208
  decide +kernel

theorem part_rlrrllrlllrrrlrrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0d9b360b66c6cd86cd8d9b04d6c6b616cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36366c3671b360b66c6cd86cd8d9b04366cd86cd9b05b36366c366c6cd826b635b0b66c6cd86cd8d9b046cd8d9b0db361b1b360b66c6d361b36369b41366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_rlrrllrlllrrrlrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_rlrrllrlllrrrlrrrrl part_rlrrllrlllrrrlrrrrr

theorem part_rlrrllrlllrrrlrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_rlrrllrlllrrrlrrrl part_rlrrllrlllrrrlrrrr

theorem part_rlrrllrlllrrrlrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_rlrrllrlllrrrlrrl part_rlrrllrlllrrrlrrr

theorem part_rlrrllrlllrrrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_rlrrllrlllrrrlrl part_rlrrllrlllrrrlrr

theorem part_rlrrllrlllrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_rlrrllrlllrrrll part_rlrrllrlllrrrlr

theorem part_rlrrllrlllrrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllrrrrrll : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ba744db236b9c3673826ec7610dd3a26d91b67386ce704db636c20d6cd86d9c16cd8d9b0d9b1b3609d8ec2d9b1b361b36366c11e70ec366c3ce1d86cd8366c6cd86cd8d9b0399b361ccd9b06cd8d9b0d9b1b36026b66c35b360b66c6cd86cd8d9b04ec7616cd8d9b0d9b1b3608f3879c1b361e70f38366c1b36366c366c6cd81d8e366c3b1c6cd8366c6cd86cd8d9b010da6d1ba744db21b4da374e89ad9074e8b66cd86cd9b04d96b6635b308d6ce1b6706cd8d9b0d9b1b360763b0d9b1b361b36366c04e9d16ccd9b0d99b3609b2d6cc6b66c11ad9b0d6cd8366c6cd86cd8d9b036c6d86cd8d9b0d9b1b36020
  decide +kernel

theorem part_rlrrllrlllrrrrrlr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8da6d0da6c6d36835d3a26b9c473a2d9b361b366c1365ad98d6cc21adb1b6135ce23a745ccd9b0e66cd826cb5b31ad9840d9a6d3686cd8da6d06d9368d74ec26b9c435b26d1adb1b6135ce880
  decide +kernel

theorem part_rlrrllrlllrrrrrl : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_rlrrllrlllrrrrrll part_rlrrllrlllrrrrrlr

theorem part_rlrrllrlllrrrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8da6d0d9b1b4da0d74e89ad91b2d9b361b366c135ad8d6c21ae9d135b239c5b366c366cd826ad6c6b6103669b4d86ccda6c1b4da35d3a26b64369b46ba744d6c80db26d1b731b984dd8ec21b9c4db236b98d73826ec7610798f30b66c6cd86cd8d9b04e9d16cd8d9b0d9b1b3608e66cd86cd9b06cd8d9b0d9b1b3606cd9b0d9b360d9b1b361b36366c04dcc7985b36366c366c6cd82763b0b66c6cd86cd8d9b047638d9b0ec71b360d9b1b361b36366c0d9b361b366c1b36366c366c6cd8086d368ec71369b479c3b08d9b3668d9b3606d6c6b605d8f30d9b1b361b36366c0e9d86b4d9b0d9a6cd809ce366cd86cd9b0366b6635b302dcc7986cd8d9b0d9b1b360763b0d9b1b361b36366c040
  decide +kernel

theorem part_rlrrllrlllrrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_rlrrllrlllrrrrrl part_rlrrllrlllrrrrrr

theorem part_rlrrllrlllrrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrlllrrrrl part_rlrrllrlllrrrrr

theorem part_rlrrllrlllrrr : start.r.l.r.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_rlrrllrlllrrrl part_rlrrllrlllrrrr

theorem part_rlrrllrlllrr : start.r.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_rlrrllrlllrrl part_rlrrllrlllrrr

theorem part_rlrrllrlllr : start.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_rlrrllrlllrl part_rlrrllrlllrr

theorem part_rlrrllrlll : start.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_rlrrllrllll part_rlrrllrlllr
