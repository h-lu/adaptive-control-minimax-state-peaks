module

public import PeakReview.Proofs.MixM1.Part0010

/-! Mixed root 1, leaves 215429 through 234933 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllllrrlrllrlrrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cf8f41e0e7747b03cf00db1c6b72686e791e0db0e9678d744d80ecd987339a39c3a6ad60738e8d6974e886b98ba6ad9a18d69741f1b1ce60db1b866b6636669b366036b399b06cce6c3a39c6ad580db1b86b661ad98d9a6d983d41b339a3a3a5ab66881b4cd35a97a89ac6c1e4f0e63a71ab5986a6ca366c6cd872d99ac6cd983750dd460da9569b34d99ac2e4e53a9540
  decide +kernel

theorem part_llrllllrrlrllrlrrlrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34e71b0e8d69acd3669ac18d66cd17a88e97a268e71ce1bc39c1ab6686b336746b0e71b1ad351ce39c399ad03ab660733639b1d30ea35ac6acd399a9ab061accd9a2e9ab5a6684d6cc5e8839b346d9b06ab59a1b4da89b34dac2e46b4d35a69ad0ce93a9479b0ec3669b4c733637266c0eb4761ad583b347706ad5a1ba235a6b46b31b4d68d9a61d54c6ab59a6a26acd669ac2e40
  decide +kernel

theorem part_llrllllrrlrllrlrrlrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7ce1dc0e9c78e398e7873683b361d80f3637341ce70db83669ce360f358db3403b473707636b06b6635738c1ccdb0d9d1acec0e9ae41d8e39b1cce1ce39b183b1c6cd356366c6b303b1c6cd35a366c6cc1d8e356ac03e38738dc7386e39e076381f31dc0f1e1ce398f1c736076cd87601e373439da0e6ce1b587366c39b380f1e1cb6c396cc1ab663a66d8e80f38e718d9ce3073366c6cd31b366c41cb66c6ccc736366c60e66cd358da6b200
  decide +kernel

theorem part_llrllllrrlrllrlrrlrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrllllrrlrllrlrrlrll part_llrllllrrlrllrlrrlrlr

theorem part_llrllllrrlrllrlrrlrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7cc3f31dc03d1ee380e7c3c399d1ce3cc06e791d81da6b9839c6d878e35b074ea0f86b662dc41cb7336c3c71b36039dc3e0e674738ec03b398e730738d9b0e786cc3573346cd36b01d9ac399a738d874738ea00
  decide +kernel

theorem part_llrllllrrlrllrlrrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrllllrrlrllrlrrlrl part_llrllllrrlrllrlrrlrr

theorem part_llrllllrrlrllrlrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrllllrrlrllrlrrll part_llrllllrrlrllrlrrlr

theorem part_llrllllrrlrllrlrrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f8783d9b03ce1ce359b31d8ec07369e1ad1d9b403c9f47c0773639b0e703ce1cb66cc3d3b00367c386cde741e074cec70cfa18d6c5a3b86e61e637381ba1ba6ad68387337270ce60ec6b269b4d723a8d3946e74359d0d8d6c73986b4d9a1d389cda3300
  decide +kernel

theorem part_llrllllrrlrllrlrrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e4fb47607b36639cc03f8783dc9d00d9dad8d9ce03c766d01cf6730ece701dae63673801e3cd0de70367386ce706acf169a8d99ac6cce680e71b3730e66dc06b6369ad86ad680e6d1b51ce6c366b41b3986b58e99b63831e70ec3731e70366746e34d9c1ab56683b1e61b3a1ad620f707c1b3c70e7b83c0db86b86b4f387077435cf03b169e71b360f3801cbc6b61ce68367386cf1c1ab3c5a6a366b1b3366806e6c39b383ce91cd9ba035b4c72cce6746a0d6cc7638d71ac3b37071b8d60e66b27713359a80e67361e38e6366e1ce074d6a1dc3b0ec760d669cd3661ad5800
  decide +kernel

theorem part_llrllllrrlrllrlrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrllllrrlrllrlrrrl part_llrllllrrlrllrlrrrr

theorem part_llrllllrrlrllrlrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllllrrlrllrlrrl part_llrllllrrlrllrlrrr

theorem part_llrllllrrlrllrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrllllrrlrllrlrl part_llrllllrrlrllrlrr

theorem part_llrllllrrlrllrl : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llrllllrrlrllrll part_llrllllrrlrllrlr

theorem part_llrllllrrlrllrr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cce71d34d69b341f1c1b3639c74e1ce3ce2706b43ccd8e66c21d8ec366ccd8d99cc0e71cb5ac0d9b1ec38f8e26e43e741c79c6b43ce88359ad06e6731ce39840
  decide +kernel

theorem part_llrllllrrlrllr : start.l.l.r.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrllllrrlrllrl part_llrllllrrlrllrr

theorem part_llrllllrrlrll : start.l.l.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrllllrrlrlll part_llrllllrrlrllr

theorem part_llrllllrrlrlrl : start.l.l.r.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9ce1b3c703d8ec1bce06e70f383a74738da8e66e660366c672e4f1b80793e383f819ce366e6660d9b36a0738b9d3206cd8b4d9b16366c5b46cd8b0d666b4d68b71346ad731b985ce2680
  decide +kernel

theorem part_llrllllrrlrlrrll : start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x799b31b3660d9b9c73837286d9b06b4d6836cd873366366cc30d9bb0d86ddc1b06cd359a1b8d9d1b39c18dd4366b616d5ad09ad8b0ee1b3670d730c6e1ae636730b56b1b335366d3418da6d175ad1035b0ea7511d8ba66c6d33a613a745ce20eb66373077386c3b835a6b41d9b0d9cc6e6186ddc1b83b9d8360d66b46ccd683ce1b63b0c6d1b362e71ce1ce39c13b1c9b3687539236cd89d38b941ce9c7383728e717336366c26b58e8ea741d9b139581b36236716d33698d99b4c2798e8b40
  decide +kernel

theorem part_llrllllrrlrlrrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb1c3dc3b0f1e0f387c3c39c7638738db1d8073731b9c1da35b600d9d8ec1e99e38db361b0f1c7b836c03ce1dc3e0e71b661ce36ce001dc3d83e706e1b371ba1d6c1ad07c70da366ec3760d6c6cdb03b16c00ebe1e71b398733b3806eb61d7600e719e2d9b6c3c371e00fd0fa0f6079e706e01af9c1ce35ad359cc0e9b366b01d6b72703cc6d75800
  decide +kernel

theorem part_llrllllrrlrlrrl : start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrllllrrlrlrrll part_llrllllrrlrlrrlr

theorem part_llrllllrrlrlrrr : start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x766ecda0de81adb38d9cc1bb600
  decide +kernel

theorem part_llrllllrrlrlrr : start.l.l.r.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrllllrrlrlrrl part_llrllllrrlrlrrr

theorem part_llrllllrrlrlr : start.l.l.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrllllrrlrlrl part_llrllllrrlrlrr

theorem part_llrllllrrlrl : start.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrllllrrlrll part_llrllllrrlrlr

theorem part_llrllllrrlrrll : start.l.l.r.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e71cc738e60d9b316c6b1b33c5a74b435b0ed61c35b1721bd134e7268f3687536cc36a86c7368d355ab51341ccd9c355aab40
  decide +kernel

theorem part_llrllllrrlrrlrll : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad3669b335859a8d9d4a8d6c6b5a5619b5a46cd8d9a366c6db13433572ad1356b35146b35672cd3456a0
  decide +kernel

theorem part_llrllllrrlrrlrlrll : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6f8f41f037d87703e3b4036da1b1b59b31361ba746b367036c3ba1b3a399d831b5c80e9c74e86b4e5d30738e9ce0d86e337470ce99873c8e74399b61b638dc740e5ccd8e61ad98ead6036c6e1b639d81d3a1ae63ab58307cc79c0ecea0f4ec1c36b479c1ab663741d3ac31d3b30d390f6387b1c1ec783b81d8ec366c6b61b36366c0ec761aad660ed1d86b3366686e881d2d33635b3175a89d2d1b0d5ad159a9b35366b0e3a936a535aa56035b1b3e18733a8e71b506ed1363639c746b4e9d0c6f21d2f44d0d5b30e669b2a7d0cd3a74719ca1d40
  decide +kernel

theorem part_llrllllrrlrrlrlrlr : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x793ba3e03972d9b61b3607c3a786b6369d00df1c1f3663720f172d99cd1d8e00d7c386be6d07c06d9d1b36c0e6d1e0d9cc5da390d9cc5a6d36c35a8e93650e5b39c367381b635b83a6b35a81b99d1b8db03a6e381b336b1c336b918dcc7986cd36c1ab66386d3a38d00db70d6c1f383c70f1749cf4360ee3d81f81f0e9d1ad36740d9b16e03599e8ce8d61acd4e69a6e2b00
  decide +kernel

theorem part_llrllllrrlrrlrlrl : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrllllrrlrrlrlrll part_llrllllrrlrrlrlrlr

theorem part_llrllllrrlrrlrlrr : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f1e83dc0db3b0e9ada06d83e3e07ce81f0f1c6b663a760373363a6b600d6c6d87c38d8d9ca8eb36741b31d2d1ad3715a0373686e38db30de1d86cd9a0d9acc6d5035b1be18738d98d9c6d341b5b0ce635a39c6e35c1e86eb0c6e8cd83ba19a6b35a32e51db1d83d0f18d6c6e61d31b26e8a0d66cd1d541d368d66b0d9a6d3361d1aad5a20
  decide +kernel

theorem part_llrllllrrlrrlrlr : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_llrllllrrlrrlrlrl part_llrllllrrlrrlrlrr

theorem part_llrllllrrlrrlrl : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrllllrrlrrlrll part_llrllllrrlrrlrlr

theorem part_llrllllrrlrrlrr : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4f1ba1c6e6b44e1ce39d1ab583a35a733639c7309eb440
  decide +kernel

theorem part_llrllllrrlrrlr : start.l.l.r.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrllllrrlrrlrl part_llrllllrrlrrlrr

theorem part_llrllllrrlrrl : start.l.l.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrllllrrlrrll part_llrllllrrlrrlr

theorem part_llrllllrrlrrr : start.l.l.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x797387ad60e1b93d69b341e035e3b078cd9b6d86873378d9b06d80db1d8738d9b46ce6601bb1c3b39c771ae606e71d80dce1cb6ce6367380dce35c6ce801d8f0e71af19c1e3c3678f0f0d801b5a6cd0e71b34736366c1d23746cce66d430d731b39c1b46d334dc9b1ad431b5a93c50f336399b3073636e1b0e71b6cd836c0d66b1b06d9ac399b51ccda7061b3670d6f0d8359b343c6cd89ad1acd58770db1ad8635b0d673a2e4d41d23a5b33699a274e8b900ece70d9ce06dc6d83635a74e8eb5a0d83b70db81be06d8e6c3c6cd98d9b40e66e035b166c6cd8b3a586ccd53599b368b300
  decide +kernel

theorem part_llrllllrrlrr : start.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrllllrrlrrl part_llrllllrrlrrr

theorem part_llrllllrrlr : start.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrllllrrlrl part_llrllllrrlrr

theorem part_llrllllrrl : start.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrllllrrll part_llrllllrrlr

theorem part_llrllllrrr : start.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c6cd87436cd874d9b1b3610d9b1acd989ba36cd8836731ccd8e71cc35b06ce70d66b4399cc6cd8d9b086cd8d9a6cd863b1ad86b63666cc40
  decide +kernel

theorem part_llrllllrr : start.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrllllrrl part_llrllllrrr

theorem part_llrllllr : start.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.r (by decide +kernel) part_llrllllrl part_llrllllrr

theorem part_llrllll : start.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l (by decide +kernel) part_llrlllll part_llrllllr

theorem part_llrlllrl : start.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4ce98e6366c69b474cd83a9ad475336a627346d346b4d9a3666cd0d735a2b4751ad2e9399b1d38d61d1a6a36b52a1ad436b51d356a8c366b49b41aad690e669d34cd86d337463aa0
  decide +kernel

theorem part_llrlllrrl : start.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1da6e91d3a4d1aec4d6b168da6b40db5368d6b46b5a074ab3535b1669d2ac0
  decide +kernel

theorem part_llrlllrrrll : start.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab662d35ac5a356a3669b3616b589ad35a2d1ad4ad6b160
  decide +kernel

theorem part_llrlllrrrlr : start.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d9cc6ce70366f0c7c339c75ac1b81b34d636d26c6cd03b4d6c1b368d9b64366c60f336399b06e6c4d8da7436b4e66c31b46e94da0d5ac1d9ad0d6c6b4d5a87483b39c3678e079c3e0ec761b669b36073a3ad603ce1e70763b0dc6d86cdcc0db1b61d66cc036b36689ba478b69346d6a399b1ccd98636b3588da6d85b36626b4076731b39c0f1b1cd86e6e0d8e6cd81ccd9c355ab501b9c731ce39c0e6e398dc6d3835b06d9ac61e3b0d5acc6d518e9687a6d83e19b66c63a1ee0f836cd8c6d81d334da71b40e73368e71b50d690e9b61ad399ac1ad33d19a6b4359a9b34da543a46b366335a06cd4d359b52a720ecd8e66c1b33a5a6356a6cd35a0d6c40
  decide +kernel

theorem part_llrlllrrrl : start.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlllrrrll part_llrlllrrrlr

theorem part_llrlllrrrr : start.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36359b313d1b362366c749ba4366c6cd366c26d6c36cd9886cd8d6c4e6b620
  decide +kernel

theorem part_llrlllrrr : start.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlllrrrl part_llrlllrrrr

theorem part_llrlllrr : start.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlllrrl part_llrlllrrr

theorem part_llrlllr : start.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.r (by decide +kernel) part_llrlllrl part_llrlllrr

theorem part_llrlll : start.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.l (by decide +kernel) part_llrllll part_llrlllr

theorem part_llrllrll : start.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b6370d8e6c6cd86c3671b1ac6cd8d9b0d683659b336706cb365b360356cd874b7311b3359a0db61b1b361b5a358d9b06cbb1c396c356cd361ad06cd8d9b0ec668d9b1b361ad0366c6b1b38d6365c86b4d535a6cb641b2cd6cd0d59d41cb64b99ad8d84d5a96cd8d9a6c239669b2b06d35a366b0d5b2d1d683ac9d1d2399b63616b69c26cd8da6b46ce0b666b358d6846b662e93666cf0d85ad9880
  decide +kernel

theorem part_llrllrlrll : start.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b366c2d9b361366c6b63685b3635b1ad08d6ce17989b3366c2d66cd84369b1d8cd9b1ad835d8ec06cc6d3635b1b60d69b0763b0d9b1ad8399d8ec0e969d62ec46b4e97482d9b1b361b3a5d2366b9046ce35d8e86d833671ad8db04d6c6d1ad3a5d23a746b905b3635a366b91b35820
  decide +kernel

theorem part_llrllrlrlrll : start.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae9d0da3699ad1ad686b636968d69b2d06e8e9d40b69b1d63b0e968e99d63a04eb1d1d63a86b46b746c68b5ad8da13666cd8d85acd9b1b3608e9d46ba905d33a6363b4d85d989ad6c6c2ed3611d2e93b3176208
  decide +kernel

theorem part_llrllrlrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8d9b1b360d99ad68366c6c6d2d91ad36365a8366b4d86b6686b366c6c356b60369b1b3366c6cd835b3635b035b1b46d1b6360ecd8d6c1da6c1b33635b016ccec761b1d8e8ec609d339c368d6c6d1b361b1b336366c3582d6c6c6cd8d6c66c11b33b1d86cd8c763b0ec60b5d8e8d8d6c13669b363363b19b05b3366c6cd820b66b1b361d2e91d63b0d6c6d81ad763b06e90bb4d84d99b363a66c16cd9b1ad823b4d85d989ad9b1b42d6b636104
  decide +kernel

theorem part_llrllrlrlrlrr : start.l.l.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ada6c3ac3666cd8d686b69b03a66b668ec0d66b46cd61af4da1d82d7663a11b3635a3696c86ec62d69ad0ecd8d6c1da6d06d3366c6cd8366c175b1b43b30d9b1d82365a74bb1d82d763b041ad8da37496b35a0da66b4359ad1b3587663a35b1d82e9763b046b6368dd8c5b480ba66d98ec1ae986d3635a366b43b31762366b46b58762e904
  decide +kernel

theorem part_llrllrlrlrlr : start.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrlrl part_llrllrlrlrlrr

theorem part_llrllrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llrllrlrlrll part_llrllrlrlrlr

theorem part_llrllrlrlrr : start.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b33a6758e86b42d99ad8d84d9b1d63b0eb1d836685b363a71b1ad08d6cc6cb646b4d96c86ad365b2356a6cb640
  decide +kernel

theorem part_llrllrlrlr : start.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrl part_llrllrlrlrr

theorem part_llrllrlrl : start.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrlrll part_llrllrlrlr

theorem part_llrllrlrr : start.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4e5a359ac35b4e16e6235b61ac6cd86b66c3968d69ad03969ad1acd86bcc74368dc66d8d6c35a369b1ad077438da66b46b5a02da71ae66c6b60dd8ec046b358d9b0d99d335ac760db05b374c7420d9b1b361cd3741b36366c35a1b36366c399d8f3066cec74366c0d9b1b361ae9c34f31d00
  decide +kernel

theorem part_llrllrlr : start.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrl part_llrllrlrr

theorem part_llrllrl : start.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l (by decide +kernel) part_llrllrll part_llrllrlr

theorem part_llrllrrl : start.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x764ea3a98d8e71b1b38e706b4d366c6b41b34e66c365b363581ad93a8ec983a751b1b1b335b1b0d99b6360d5acd1ab59a0e99a0d669ab66c3b30f13a661b33a9d466c0
  decide +kernel

theorem part_llrllrrr : start.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b03666c6cd8d986cd358d9b1b360399b1b363986b34d9b1ad06ccd9b0d5acd0366c6cd86b66c1b36366c3586cd8d9b0d6cd8366c6cd86b41b36366c366c6cd8366c6cd86cd8d9b03666c6cd8d9c1b363668d9b1b3600d9b1b361b36366c1b36366c361b34d6366c6cd0d9b1ac6c1acd366c6b0d66c6b6360d5acd1ab59a06d9b0d8d9b0d68d9b1b361b66c1b6c361b36358db360dac6c0359b346b359b06e1d68ea346ccd6356cd83669b31ad0d5ab46b4d5a8366c6ccd86cd3666cc1b58d6b406ad99a359b0d3a7463a5d26cd98b5b311acd35ac366b0ea7500
  decide +kernel

theorem part_llrllrr : start.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r (by decide +kernel) part_llrllrrl part_llrllrrr

theorem part_llrllr : start.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r (by decide +kernel) part_llrllrl part_llrllrr

theorem part_llrll : start.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l (by decide +kernel) part_llrlll part_llrllr

theorem part_llrlrllllll : start.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad64ae94d68d99a6e9363616ba5649b33668ba46ad0
  decide +kernel

theorem part_llrlrlllllrlllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab564
  decide +kernel

theorem part_llrlrlllllrllllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d4ad2d974d1726ad929a2d356ac94
  decide +kernel

theorem part_llrlrlllllrllllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x78e2e97388d745d90e97470d96e2d91e38ba5ce21b2e4bab923a9740e6730d96d33474d8ae52dc56ca74d8b1ca863a5d1c6c6ba2ec8e9743986b4752d5e4b24365b25a7528dcac732dc5b21b4db0ba5b4ec2365cd1757241b6372b0f1c5b2f191b636c2e96d36c206b46cbb135a36369b2ec46d30e55ca9b8ad9474d8b3d146b4e55ca8d67316cc9d370b40d5b2478e2e97388d745d710ea5e91c3996e2d91e38ba5ce21b2d9a2db2e688ea5ea40d9b0d96d334674b7133c934d745b26b2e474b71347a4b0c1ae8e34d5b25d5b24752e86c363a9e551365ccc583596ccd0d96b52d3531d4aab9597334e5346aab56a919a752a618
  decide +kernel

theorem part_llrlrlllllrllllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4da732d9a439b42da731cda1ad35a6cd2d4366b41ac8dca9b2dc51b4ec2e9d3c135725d6886d372a3c65b3926d3b0ba74f041b1ae4da36369b2ec4730d56a9b8ad947362b946b4d56a8d9a5b274d8a0d724365d89ab4bad11cc6d35976235a6c16ad395a96b934c31b4cd356975689ad1b0ce9d5443c578bb1351b4da78cb672439b436369b4da1cda1ad35a6ce4b64366b41cce21b4da6b90e6d0b671ad354ea18d9c5b626ad92ead11b4c6d369c5b6708e5c9b416cb64ec57296b4db14d50c0da69a74da360d696b49ad929a6cd8d3b1346ad4d68d59ac39364d55ab949aab56a45354e97499b31acd4d9a8d5a9ad0e4e646ccad50753aa0
  decide +kernel

theorem part_llrlrlllllrllllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrlllllrllllrlrl part_llrlrlllllrllllrlrr

theorem part_llrlrlllllrllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrlllllrllllrll part_llrlrlllllrllllrlr

theorem part_llrlrlllllrllllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccb9b1365d88d698d5b8a738b9b11ad2eb135a0d6365b31cd2b94b65729cd29aa18e97271b1b2ec4e972361ab91d4f2a88d5b25a74a36a9ab7146d3c2dce135a5d6886d36a8e56cd26d3c2e73841b1ae938d8db26b91b0d56a9b8ae51b62b51ad355aa366969b6283a4738ba6c4dc5d88d69c365b8a738ba7311ae4bad135c83968d973347362b94b715ca73629aa186d334d5a5e89b46c2dd544d5b25a0d96b48d974acc6aab556ad49ab56456a918d973345a7529b1d2e8e3635c5d91d2e8730d5b23a9ae551365ccd163a958751ad4e88d5ac95a8
  decide +kernel

theorem part_llrlrlllllrllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlllllrllllrl part_llrlrlllllrllllrr

theorem part_llrlrlllllrllll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrlllllrlllll part_llrlrlllllrllllr

theorem part_llrlrlllllrlllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cb668ba934e6c716cb6689d4b0b5752c936395cd8db09ad2ea472b56cb485b2d9a2ea4d366c6d85b2d9a2752c26ad64b4399c738e0
  decide +kernel

theorem part_llrlrlllllrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrlllllrllll part_llrlrlllllrlllr

theorem part_llrlrlllllrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6718ea71e16ce3636a66c60f1b65839d1c730d9b38d8d1d7246ea86b4369b4d5a873685b5356a39cad6c4d437395a0d46d356ca39e17709ad2eb10da6d51ab53a785b70834dc99a6d4d72361ad365728f15a8d69ad1ab4ec50721ab9397236365ae91b4c2dca96d94c4d99a72f1363617a21ab6718da6d395b4873685b64e639c35a6b4d5a1b35a0d90da6d1e85b54cd8c6cbb13a5e236369b2ec46d30b569ab2d7251074d33a746c1b2d3a535699b1d1c9aad59aa4a3635a669b38d68d9356a66c747486d695835a0d65ad2696b2d25a74acb65a575292d0f15b1b6718da6d687685acd5a743078db073a363a70734d9c6b46b236b2d6923d31d6660d99b06b2d724e5a3399c5c98cd690d696e9348
  decide +kernel

theorem part_llrlrlllllrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d4ae56d8e26b4b472b5a44d697648ea56b52371788
  decide +kernel

theorem part_llrlrlllllrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlllllrllrl part_llrlrlllllrllrr

theorem part_llrlrlllllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrlllllrlll part_llrlrlllllrllr
