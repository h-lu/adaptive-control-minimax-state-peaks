module

public import PeakReview.Proofs.MixM2.Part0023

/-! Mixed root 2, leaves 422794 through 440636 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlllllrlrllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad62d394e568d66a6cd356871b49ad62d1b38cd4d50d666b34d0da4daa53569cad358751a6a359aad46ad355ca86749a9b4d6ab42b0d9b1acd1ccd69b06b5a1acd68e1b353666b438da46d5acc38dc6367466a1b39c35b0d9b0d69b46c3666cd1b34d9a1b61ad359ac383ab4d61d87631b356cc34dc606acd4d95a6b41b34e99a3a356aa536a5a8e568e99cc6d33a61ad472ad34d5a6a6ac29ab58b5a946ad98b53509cad354d999b29ab50cd74aa91ad62ce5355a35a6cd866d26cb1b3a2d4e560dad0d669b4cd136ad161ccd353a66b30f2d1d4765a436a8da9359b2ad51b2d4d9c56a1c723595b4ad2c5754a0
  decide +kernel

theorem part_llrlllllrlrllrrrlll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3b383b360ecc79986e8db06e36c0d9b39a1d9b076663ce38e60e9d1b536b03a746cd80d9ab51b358e4735a46ccd93686cd99b343566b46b523d1b36343746c6d26b903a761d8ec1cce9c1d33b1ad0ea1cce70d68d691aea9346d64e9ab238d35b514d1d8db0f31b983a6d1d8db03cc6d1d9c36b06ada60e7474e86ce61d33b1a3a0da9d1b2b665a89ba4369b2b4c6b636669a9a1ad646ab549b536b238d1ac1b4acad5b315ca6a683b19b276339c61b4cd63749c6cc1b36334d694d3656936731ad1ad26b6331ac6d68ae5235aa0
  decide +kernel

theorem part_llrlllllrlrllrrrllrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x734ee1d58ead0e1b4770dc4d0df06c7a70e3ad351d99cac1b86c9d4eb238d0359aad472cd4e56a0
  decide +kernel

theorem part_llrlllllrlrllrrrllrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce3779c1ec0fce0f601f3870f9c3b03b365368771b326d407cc7983ccd369a1ec66c6e4d0755a8ecab501e3ec3c39c1f9c1ec1e3c03a791d98ed3036799a3cce607698eb5360e9d00e71f0f83dce1b360f9c36c07b3639c738371ce3600e7cc743da603f383ce07e61e7807731ce361b8d9868f63b0e71b1b8e0d07b19ce70e1b4d83d8d9ce0de0d9b26c0f38ccd94d879c66cc6b1ac07c4f630ed31da9c0ee38e35a3479c6c6e1b3391a1d64ead3003ce1b3a1e31e34d1eccc743d98e83a7436ac6b5986c3a7471b23cb34d9587a66cccd074eb074e8c73a3341d9b0dab590ee18ecd86ce87a30f663a3a707b36363641d68f0764f0d86d969b1a36ccd3658d0e750e744db26d646c6c80
  decide +kernel

theorem part_llrlllllrlrllrrrllrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlllllrlrllrrrllrll part_llrlllllrlrllrrrllrlr

theorem part_llrlllllrlrllrrrllrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x79376383ec99e4c3d9b18e0e9d07711f2d1f266c86c3b20f61cec1f66c69a1f38cd07387b2d23dc5b260e70738cdc40ec6726b1d2d4763a393b2d20
  decide +kernel

theorem part_llrlllllrlrllrrrllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e8fec0f83e3b30dc741e7667201fcc7874e0f63a360f38d87a746c07e3c39c39c6c1e9c7386cd807b31c74c3d99c8ea01fd83e701fb07ce01d69b3631b36371b10ecd698db8738d8c03db31b6473360edc6c3b8e0e69b903accd3654759a6ccb400e7877b6683ec07ec0fa0f98e66c3661eb301f63c39c73839c738738dc03e5ce1ce39c03d9b1a6c87b3340ece71b1b38738d8d981f38e70dc6c39c6e1ba3601d999acc3d969a800e7568763ab541d8f0ec61dce361ec741d63a0f58e8e0e6cd996a6ad0e6ad4d5a839d073710763ace356b03b1d9c0fad0f60e70db334d61bad07360e71b1cd8e00
  decide +kernel

theorem part_llrlllllrlrllrrrllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlllllrlrllrrrllrrl part_llrlllllrlrllrrrllrrr

theorem part_llrlllllrlrllrrrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlllllrlrllrrrllrl part_llrlllllrlrllrrrllrr

theorem part_llrlllllrlrllrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlllllrlrllrrrlll part_llrlllllrlrllrrrllr

theorem part_llrlllllrlrllrrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1bc7835f60f03d3730736366cd461bc721ce3669b33439e1c3b5a1b88e99875ce1ccd8366cd6366cd06cd5a83ce87356cd0c39c6cd8da366c760738d66b30738d69cce439e1b41ad356cc6360371c7b0f0f861d8ec3783c761d8ec1f383c0769b60dc6b51ad23d1cb0d9d46b929b439ad8d687368d9a6cd0d69b361c1d9b4371d1b48738d5ac3669b3467235b5281b38e4e53966a371b586e31b8ce4735a39394d60d5a95a9a6ad4d96a34e94d6a539580
  decide +kernel

theorem part_llrlllllrlrllrrrlrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x738d9a6cd439c6c371b586e23ad36c1ba1da31b68e4e50e66ce635cc1ce359b34d0733639c6d0766c3ad83ad18eb4d9a1b686da8c0e6731b38d9869ab56626b2d9a68a6cd366c3393a946ad9a2ae951b363670e71b1b360b5a6a6a6cd35a35a1399a6b1b36398d9a1752366c6ce3616ad5926b2d69a28d9a6cd85d2754a6ad62a0
  decide +kernel

theorem part_llrlllllrlrllrrrlrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8f0ec760dc79b06e3b3681e3b0dc7603b361d9b0763ce0ec79b03b1d9c1dc3b3600e6d1cce70e71ce06b6366c36c9c6d9361b64dc8db89b90366cc6cd9c1ad06cd731b360da6d1ccd39c6c1b34d9b0d5a06b4d6c39c6c738e60d9cd1b33661b2d99a1b2d668c39c6ccd9a1b34d9ac3a3a906d3b0e71ce1ce39c0d9b1b661b64db237389b6436c9b646d9b84db881b3366c366c6cd8358371cce6399cc1b635b0e71b4c6e4e36c9b0366c6cd986b036731cce61ce398e71ce06cd8dc9b0d9b1e2ec4da0db49b1b1ad6c4dd23660d99ac6cd8d611b35a366c73360d9ad1ccd9a1ab661ab66880
  decide +kernel

theorem part_llrlllllrlrllrrrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlllllrlrllrrrlrrll part_llrlllllrlrllrrrlrrlr

theorem part_llrlllllrlrllrrrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x770f0eecd681f603d8761f69b80eed803b1e70763b81b367386bc0d9ad360f1b363668d9b1d81b35acc07c70f3839c76c6c3b36371b01ccecd86d5ac01d6c73398399ce1ce39c1b363668e71b1ccd8356a0eb686e635cc365a9ccb5036ad4738e639c6c356cc473667334703e38e63d1d81ce39c39c73839c738736361d8db0e71cd06ad41d69ccd0d9cc733986cd8cd64e786c66cc81ad66cd0e71cc738e61b334d9c6c23b47334d9a355aa00
  decide +kernel

theorem part_llrlllllrlrllrrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlllllrlrllrrrlrrl part_llrlllllrlrllrrrlrrr

theorem part_llrlllllrlrllrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlllllrlrllrrrlrl part_llrlllllrlrllrrrlrr

theorem part_llrlllllrlrllrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlllllrlrllrrrll part_llrlllllrlrllrrrlr

theorem part_llrlllllrlrllrrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7c3c3e387e1e07b19b1b0f70cec70d981ecc3d9a0e9e981bb3276710f47b06ea06ccc3eb41e1f8e0fd87603ccee18da6c1ee1c6ccd98d80fc66c1f633c6076b0f95a03e27e1e07c71b1a3e70f0f1c3607ac3d6683ac9d6980e9d86cd87303669e568f2ad50dd0d9394e9d619a686e38e4f163ccd39587b19a6b341d8ec1cea31ba331d568ecacd436364e506b358d99ac0d69e393351b34ec6c9a6e39306b5a86acb5a569a88
  decide +kernel

theorem part_llrlllllrlrllrrrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1bc363b1d4eac386c76371343d8763c1b87ab51da5a86c3b23ce1d4eac386c0d59aa72b4d6a8366c69ca6b4a6cad46ce635935a96366c66a35ac56ca1d50
  decide +kernel

theorem part_llrlllllrlrllrrrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6f9c1ede01f38e70d9b0e71b1b8e03e71ce1ce37073398e71b007ad0f660f56a1eb64c07e3c0fd8780ee38d69b0799b38d98da03d9b07ccec607a8f568037bb07e03e738731cf0e60ece3a700fe1e0fe0f01af38d93668db26d079c6a6cd91cd37200f98f307b34d4799a07ce37079e1b80f5a4f2d3003ec1eb6074e8ec760f2d2d91d96c96c874ea23ac75a86e3606f60f66c0f27c61d98ecc1d99b316b48f4e8d8dd1c3365c90eb1d61c1d6a3ad583a746e00ed19b8c79668ceab475668366c366c63ce334dc51ec66c6b41d8ec1ba31b8cc1d66c370d9ad61a3d9a6b343b34d6681dd0770c7b19a3d33436b46d59a0e746c371b1a06b4cd4d8e59a359ad46b4a6b51b335340
  decide +kernel

theorem part_llrlllllrlrllrrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlllllrlrllrrrrlrl part_llrlllllrlrllrrrrlrr

theorem part_llrlllllrlrllrrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlllllrlrllrrrrll part_llrlllllrlrllrrrrlr

theorem part_llrlllllrlrllrrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1af9c1ee03c5f60f03d373079c36366b51873a7986d21ce36c6d68750e71c748db689ce2c1d7386ce70359b386b5a366cd0d5b20f4dcc1cd8d9cd460e71b363668d9b1d81ce356b30738d9ac6ccd0e71c1b56b1c3a603c761b1ce70d9b0f3870763b0f1d83676c1b36b41cec36780736c6b60d9b46ad646ad9a23b61b8b90d9b51ab6629b94366cd8d9b06d8d6c359a6b4d60d9a6cd86c1cda6c39b1b51ad48738d5ad0d9a6cd619d239c6ad9281b38e4d94da59a8e6d1b586da26ce391b35a8e4e53658356ac5729a9b2d4d96a34ea5356a94e9580e9be186e38f1b29b4374e391c79ad0e7139c8d81b3c668d99ec38e60da69ac7a3716368da60d5a6cad3561b540
  decide +kernel

theorem part_llrlllllrlrllrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlllllrlrllrrrrl part_llrlllllrlrllrrrrr

theorem part_llrlllllrlrllrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlllllrlrllrrrl part_llrlllllrlrllrrrr

theorem part_llrlllllrlrllrr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlllllrlrllrrl part_llrlllllrlrllrrr

theorem part_llrlllllrlrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlllllrlrllrl part_llrlllllrlrllrr

theorem part_llrlllllrlrll : start.l.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlllllrlrlll part_llrlllllrlrllr

theorem part_llrlllllrlrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1bc9d3a0e3e86d8e36d86e0e5b8e1b4cd6a6a6a06e683669da8b346b4d35aa6b591a726a0dd25a6d56d3346336470
  decide +kernel

theorem part_llrlllllrlrlrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x72ad4d5a9b34e56859ca6d562b50
  decide +kernel

theorem part_llrlllllrlrlrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8e71cc78e3e1c0d9b1b61b36366c1b66c6cd836cd8d9b039c6b4d9a06b6363ab51d9a6a186ccd9b0d9a6cd83b34d1b66c6cd06cd8ea0dc6ea886cd8d9cc6ce60db36366c366c6cd81b4d9b1b360399b1d9b1b346ce366c0ead680d6c6d1ccd8e71cc1b366c6cd86cd8d9b0366b1ad36681ad8d8ead4d9a6a181b34d5ad168d3a5a93b46b4e70ea1ce398e67383aa356b446d3651cd5ad1359ccd168d40f51b92d4dea31a6d23aa0eae6686b4eb0e9d61d23637263666cd86cd366c1b669a6cd8d9a0d9b1d41e8f4474d6a3ad61d2360d5b4e533506ea90
  decide +kernel

theorem part_llrlllllrlrlrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d5ccd0d6cc751d63b34d0e91b91add131b34d9b0d69b360ecd36686d9b1b341b3635a83a96ea88d6b1d4758f34d0e91b41aae5a96a0dd5239b2d36c99b2318
  decide +kernel

theorem part_llrlllllrlrlrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlllllrlrlrrlrl part_llrlllllrlrlrrlrr

theorem part_llrlllllrlrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlllllrlrlrrll part_llrlllllrlrlrrlr

theorem part_llrlllllrlrlrrrlll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74f30d6c9ad90d6ce1b366c1b35a18ee1d35b0b0d9c6d8d86ce39c9b41b35359b306d34d5a39c6c9b46cd350dac1ad8d74c36359acd47075a9383ce1e706cd8d9ac2738dc6c39c73663720d69b35831ba3a6b50d731b3661c61bc3636c6d0dc6c738da0d99b46cd368366c6c9cb646e4dc8d9a1b358d96c8ea7646ce06b4d98399b4c7335a741b4d6a1b3356369a6b4d0d836cd399a2740d66b1acd396686366a6cd356866ad92729b52b1ad668b394d46cd365c9ca366c6cb64d960d8e669ccd84d56b3545d48d69acd61749ca3659a6b1b2d3658e99a1c6d49ab668b46ab594ad0748dca6d1e2e4d8d1e39d14da3a7471b35a26d1b0735a26ab54e5699cac88
  decide +kernel

theorem part_llrlllllrlrlrrrllr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6de7506c3679d0eb4d688dd0359ab1b335a68366c798f30b744e74586cd8ece1d9b072758ecc274ec2d906d683cc6e706e1ab5359ab08
  decide +kernel

theorem part_llrlllllrlrlrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlllllrlrlrrrlll part_llrlllllrlrlrrrllr

theorem part_llrlllllrlrlrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7c70eec3835a6b50d69cad1b34e9d1672870f27919b5a23b1ba26c73a393694da1e8ea6d435b1ccd991c8f1ba88d731ccda706b5a1ad359ab0c6e8e3647306b3596a86aad536a566a9cad226ccd68d99b348e390
  decide +kernel

theorem part_llrlllllrlrlrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlllllrlrlrrrll part_llrlllllrlrlrrrlr

theorem part_llrlllllrlrlrrrrll : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x799ce1ce3da8703ce757320dc3ce87a369ce39c306e76901ced0ec74f30da740db98367673075b0d9b38d9b06b6366b01ed0f1d730d9d00da6d26d26b638ce946ce561d9cc3d0d9cc6ae69a1b398c3ad46ccd9b09ad2ea43c66d8ce91ba4d00
  decide +kernel

theorem part_llrlllllrlrlrrrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b9ec1cf607b0f66c0f87b3600f99ce06cf1c78f0366cd86cd9b06cd98e71ce01eb60d9ce39c1b670d6cd8366c7339c01f8e3c780d9e3c3c781b2d9b1b360d9b1b1ce39c03e67381b3c71e3c0d6c6cd8d9b06cd98e71ce00738e70e71b1ce39c13671b361b3636639c6e1b3606cd8d6c0d96b272d399c89b36366c356ad0d69a9ad35a10d731b3371b09b366359b33436986cb64ea4d9b3471ad620f1e1e3c1e38e70f1e1e3c09b3639c39c738738dc1ce39c39c7380e71ce1d339c0766c738366c7386ccd4ec746d3039c738738e706cd364d9b1b341ad35a35a6b435ac0738f1c39c6e1e38e704d9c6cd86e3636639c6e1b8d81b3635b03acd9a1b36366c356ccd41ce370e71ce0d56cb50d69a6b4da100
  decide +kernel

theorem part_llrlllllrlrlrrrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7ec7983ae61ad8e71b1b6370d980eb986e39b2e71a03f1c1f1e1f0f80e67874ec3c783b1b1b639807b1e703ae61ad8dc71ac6d8dc366800
  decide +kernel

theorem part_llrlllllrlrlrrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlllllrlrlrrrrlrl part_llrlllllrlrlrrrrlrr

theorem part_llrlllllrlrlrrrrl : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlllllrlrlrrrrll part_llrlllllrlrlrrrrlr

theorem part_llrlllllrlrlrrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x79c738738f8703f0db65b20df03d3b0768da738b9c681e3756c806ceb43b4798db3835b1ad80e6dd1c8367673076730d6cd86b66c1b36366c073b43b474dcc369ad00da6ae646cc9ab663a4da51cd36961b398e71d384d6c9d236731acd69a1b26ce6336a4369ad89b49ad8e8ce9403d397307c5b70f036c6e1cdb30db06b4cd9cac6b500
  decide +kernel

theorem part_llrlllllrlrlrrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlllllrlrlrrrrl part_llrlllllrlrlrrrrr

theorem part_llrlllllrlrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlllllrlrlrrrl part_llrlllllrlrlrrrr

theorem part_llrlllllrlrlrr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlllllrlrlrrl part_llrlllllrlrlrrr

theorem part_llrlllllrlrlr : start.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlllllrlrlrl part_llrlllllrlrlrr

theorem part_llrlllllrlrl : start.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlllllrlrll part_llrlllllrlrlr

theorem part_llrlllllrlrrll : start.l.l.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccdc6a68e73a89b1e4db4d0e9ad6136d14da8356aad50e4
  decide +kernel

theorem part_llrlllllrlrrlrl : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72ab5572ad4d545729caa2
  decide +kernel

theorem part_llrlllllrlrrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d5a2b53956a359a72b4d61d469a9b62a6b5ab0ab950
  decide +kernel

theorem part_llrlllllrlrrlrrrll : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7c3c3e3c1fc1e07c669ad0f9c33b870d981e71cc3e666b03ad1e981e4f8e0ed387c66c683b347ac1ba81ce8d8e0fad07c1fb0ec0fe70780f3b83639726c1ec66ce3663680fb19cc1f6336c6075a8f5680f8f07f0781ee1c731b0f9c38ee1c36607acc3d96683ac9d6980e7586cd86cc0d9a9e568eae5437439394e9d619986ce34e7163cccd47b19b1ad0763b06e31b8c9e55a3b2ae54370e4e506b358d99ac0d69b8d2d46cd3b1b269ce39306d9874ad34d5a95a6a2367a750eb1d61c637a2878cf91da63ccd8d07668f60dd41f50ec71c1b306b36568d5a74eb0cd34e54356b41ab5635a6ad438da90
  decide +kernel

theorem part_llrlllllrlrrlrrrlr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f8637ce0f0378d1c763658da87c3a7986d236c3c6da2738b1e36503ce1e3a91cd1d8e4e63587366c366c6ad9a30f3873437386ce1d8c6e4d06acd3656a6ac3572a83672d9396d306ad69369a6b4d0da90
  decide +kernel

theorem part_llrlllllrlrrlrrrl : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlllllrlrrlrrrll part_llrlllllrlrrlrrrlr

theorem part_llrlllllrlrrlrrrr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e8e5b31ce36a6c0da66b49f0d36399a686d583e87535aa30f19f23b1d990eb1d68718e74e8b078f0f8e1f1c1d9b13e38cd887668f3360dd4391e9d990eb1d687181ad3656a395a74eac3333654356cd06b35635a6ab50d5aa391b6635b7453835a9ab56436b450
  decide +kernel

theorem part_llrlllllrlrrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlllllrlrrlrrrl part_llrlllllrlrrlrrrr

theorem part_llrlllllrlrrlrr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlllllrlrrlrrl part_llrlllllrlrrlrrr

theorem part_llrlllllrlrrlr : start.l.l.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlllllrlrrlrl part_llrlllllrlrrlrr

theorem part_llrlllllrlrrl : start.l.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlllllrlrrll part_llrlllllrlrrlr

theorem part_llrlllllrlrrr : start.l.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x73719b8f072e4d6b036c3d3cc1dc71b7a0f036e706e1bc6b98da0db981ad4d6399a6b4b1ad406e5b8e1e4e80d69a6d35ac2cd1e4f38368dd44d8d99ad1b3636a6871c9cd6a2c0dab5625c9ea37496a74b744d36918cdd491c396ce1ab5359ac1d48
  decide +kernel

theorem part_llrlllllrlrr : start.l.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlllllrlrrl part_llrlllllrlrrr

theorem part_llrlllllrlr : start.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlllllrlrl part_llrlllllrlrr

theorem part_llrlllllrl : start.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlllllrll part_llrlllllrlr

theorem part_llrlllllrrllll : start.l.l.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7368cb9b14e5728d6b4c7335a9ad0716d4d6ad0a7368af1435b1b36986d85b35b0a7368cb9b146ccf465ce8a6b50d69b1d3a38ec744f466e88c39b4366acd46ce59ac44d6d31b3719c47686d4d6b22343a355a9cab51cad354e6d15ca44
  decide +kernel
