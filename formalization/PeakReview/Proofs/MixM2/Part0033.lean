module

public import PeakReview.Proofs.MixM2.Part0032

/-! Mixed root 2, leaves 581241 through 598991 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllrrlrrl : start.l.l.r.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38cd9b0d9b1b61b361b360d9c6e361ad8dc1ad35a1b64db236cc9ab5b1b10d9b646cd6cc836c0e65a6e370dc7831ce8ec70eb61ce0dc738364db32732d9b1b11ce36666c1b8db3239c7381a0e72b1b3639364d9b46d86cd8687358e719a6ec39c371c3035b30dcca6ccb66c7347311ba3665b41b36ca371b819b362d366c5a399ac35a74b4733a609b3639c2d9b1b36136c6b616b4d688d9b1b16ac6cd8d9b0b650d996cd8d89ad8d8b5a6b446ccb6366c6c5a82d6c5a6d2c6b351ab4d9b16a359ad04738e63ac3b61d0b6699cc4d9a6acd46b26cd63a16b5335621b8e70f1c339c73873384dc6ccb61ce39a1b8dc39c730674cd68d9ac399b1d823b3319d5a27669b1b4c2ead9104
  decide +kernel

theorem part_llrlrlllrrlrrr : start.l.l.r.l.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d66cd8395b3660e6c39c73835c8d9b873c1ad86ad398d9cc31ce38ccd9991ccd84
  decide +kernel

theorem part_llrlrlllrrlrr : start.l.l.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlllrrlrrl part_llrlrlllrrlrrr

theorem part_llrlrlllrrlr : start.l.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlllrrlrl part_llrlrlllrrlrr

theorem part_llrlrlllrrl : start.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlllrrll part_llrlrlllrrlr

theorem part_llrlrlllrrr : start.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1af4de719cd8e6c039f3883f13ce3366c73603ce27666cd80f9c47d01f6c3b076cd86d9b01d9b1b3686cd8d983b363668d9b1b3501db1b1b360ecd8d9b0d9b1b303e19acd86dcc36ec0d59ab01f19b636c0ed8d8d9b0766c6cd1b3636603ce3366c6cd81ec37866acd800f64f38cd9b1b3603b27666cd80f9c47d407b27878e1f0f03e85d9b0e7866b360e7199d8db2363998d0f1ce331d64dad20f58eb41f0e6661ec3b5a400d7b89db1b61b36079c4f581f323ea01cfa8f583d1c3e87800ec9af64f43c70f8781ec7478e0fcc87d606766a3b23b5a1d01ed34e60f5a1f1b478e0eb501cf69b1ce03c7ab400f47a0
  decide +kernel

theorem part_llrlrlllrr : start.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlllrrl part_llrlrlllrrr

theorem part_llrlrlllr : start.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlllrl part_llrlrlllrr

theorem part_llrlrlll : start.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllll part_llrlrlllr

theorem part_llrlrllrllll : start.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x766c3b360e3ad1d9b04ecc76685d3a88fc71cf0738e701f38e701f38e70e71b80f9c73807cd8e70d9b1b3603d9b1b361b36366c03e71c6c87cd8e70d9b1c01b2cb593671a5b348d5a9acb50d69ab51b3603b1d86cd68763b0da1d9b0ecd838ecc766847b36366c366c6cd80f66c6cd80f671ce1b3639b01ecd8d9b00d6696c9b2e1ab4d706cb64d65b435a6ad00e75a1726e2c7b323d90e70e7ca1ce0db1721d8ec38dc4e9d985ba23d99c87b341ce1acd8da35b1c03745a6c7cd8cc3d9b1b1c83d1e839e8738366c66874eb0b744e58dd9b1b361b306cecd8d9b0d9b46c07b2c379b1b181ba367960e6e06cd68db436d106ae71c6e24e59a78f439c39c6e0e50359ab45b3688
  decide +kernel

theorem part_llrlrllrlllr : start.l.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x72cdd1726c39c6e1c9d3ac2e744dc5c82ecd1dc59a13b346d9b074788
  decide +kernel

theorem part_llrlrllrlll : start.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllll part_llrlrllrlllr

theorem part_llrlrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7668d72cd82dd44e9d458f166e2c7ce370e7183e71ce1ce3700e7ca0f6587ce38d90738366ac66d21d8ed82de84e9d616c8fd1e8738738e701fa3d839e839c73807ce3390f9c6e1ce3807ce370e71c0f9c7386cd8db00f1ecb01ab53596b235ac366c701ab9c71b893669cf0dc39c7086b39e8738738e1a39669ea3d960e70e71ce0e583a771506b62e90
  decide +kernel

theorem part_llrlrllrll : start.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrlll part_llrlrllrllr

theorem part_llrlrllrlrlll : start.l.l.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d365a3365a6cb1366c6b49b32d90d696b26d3535683659cb16cb39626cd8d64e678c66a1ab4d699aa0
  decide +kernel

theorem part_llrlrllrlrllrl : start.l.l.r.l.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e35ce1b30f4ec0d9ce1ccd9c1d9b1b360763730ee03a761ccce670735cc6b0738e39c743b34d9b0d9b1b36035ce1ccd9c1d6c6cd803c74ec26c7cc3ee183c9ec0d5b26ad91b4d6a1b368d9b01dc3cc7661c39ce88df61c3d7383e01ec3e606cb59365b2d0d5a9b2d435a9ab546cda00
  decide +kernel

theorem part_llrlrllrlrllrr : start.l.l.r.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c35ce0d9c746cd8ec0e9d8738ce71c0d9b1d873b0766c6cd86cd8d9b01ce366c3671c3b36366c366c6cd80366d86e1b363b0d9b1e06e637383671c6cd8e81e66c738e61b38e39c39d31cd803ad366c1e70f360e6c1db0f38766c1c1f738e701f980dece9d81ec0f676383ce7400d9b361b39b05b3366c366c6cd831b3666cd83359acd861b3636c3662d9ac4d9b1b346d8d85b3621d8cb66c724db196cd8d988d96b26b2d640766c6b3583b1d86b4d9b03b4d68766c3b360db03ee71ce03f301b58cd98e70d66c6cd85b26cce8366c716ccd98c6cd9c33686cccb66936696d400
  decide +kernel

theorem part_llrlrllrlrllr : start.l.l.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrlrllrl part_llrlrllrlrllrr

theorem part_llrlrllrlrll : start.l.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrlrlll part_llrlrllrlrllr

theorem part_llrlrllrlrlr : start.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x738e70e71ce0f1d3b09ce439c7361ce39c1d8ec761c3b1ce8c0d9b1acd61d2d6c439c6e1b8e1d63b30ba76139d16c873639c39c6e0ecd1b66c19d63b34274eb0b9d106cd8d720e71b86cc6cd8738e70d9b0e727306cd8d66b0d696cd886b3966c371c726e2e4d60d66b640
  decide +kernel

theorem part_llrlrllrlrl : start.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrlrll part_llrlrllrlrlr

theorem part_llrlrllrlrrll : start.l.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d8ce4b6c5c9366c6c6cd8e16cb3962359ab50d56a6d8b4b5691b360
  decide +kernel

theorem part_llrlrllrlrrlr : start.l.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7a399b38738c3b98d7380e66ce1ce366c1d66cd1acd9a06b98d7383cda03b1e61ce38d9c7078d9ce1ccc1ce366c3671d83b36366c366c6d36036738733670766c6cd600ee1cec26e79847dc3e03f3879e00f387d8c0ee19738d9b0d9b09e70f0b9b1b361b8d846cb2d964d9996ccd21ad9356b2369ad40766b43b879c1b0f1e63cc23f9e07e3b00fd8e0fb1d801f9c30fcf07700739b0ec2d9b1b361ce361371b361b616cd8d9b0e6c6c30db1c696d8cd926cd8d8d92d969a90d96ccc9ccb671a46ad4d5b200f3a19ce8e667330f4d81ec6e60f836c6b987706e8d673301b363c9e616d36a366c366c4373a26c79c3d83d0da9b51b361b363600
  decide +kernel

theorem part_llrlrllrlrrl : start.l.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrllrlrrll part_llrlrllrlrrlr

theorem part_llrlrllrlrrr : start.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x738e70e71c369b0e71ce1ce370739c4da0d669ad35a0e59ce8b93586e38e4e9d85b89b2c1d83659b361ce38e4d9b06b35a6b07668d6cd830
  decide +kernel

theorem part_llrlrllrlrr : start.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllrlrrl part_llrlrllrlrrr

theorem part_llrlrllrlr : start.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrlrl part_llrlrllrlrr

theorem part_llrlrllrl : start.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrll part_llrlrllrlr

theorem part_llrlrllrrll : start.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad33663666c359b31b35836a6d435a66cc6b3358730b59c731ce386d4da8738d36139b1ce1ce3706d9b0ec2ecd1d84eb1d985d3b086b3598d9b0e6c738359a9d9b0ec2eb476105b8aea716c9ba2c39c56ace9c5823acd874e366c1d68e71b41ad366c6b368d9c2d935a5b21b3635696a6ad01d9a3ad0ecd36681d8e6398d69b3635b0e60ec67669ad01acb4d58d68d969ad2d91d40
  decide +kernel

theorem part_llrlrllrrlrl : start.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9b1b1b30ead359a0eab476835a6cd366c6b45ad326b4b0d9a6acd580eccd876687666cc0e66c6b3674478ceb20db35a1e1ccc7b36366c0f66c0fc61ec83e71ce1ce39c07ce39c39c73807b8b90f9c6c6e20366c6d1ad8c5ad8ce49b36366c366c6d82d9b1ad86ce11ae5586d2cb54d9b1c725b4b923681b35a6b360eb5a0f1d86c788f9c738738e701f38e701f38e70d9b03e71ce01b36366c2d9356a5b23656a6b2d4366c6d86c96cd49b3636636c6c2d9b11cab36665aa01b34e71ce1ce3706a399b1ea3d0e70d697480d59acb45b3588
  decide +kernel

theorem part_llrlrllrrlrr : start.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7368e70e71b83b1d85d8ec2766c36cd82ecc76684359b31b35873639c1ab536cd86d85b66c3b082dc71c9d3a2e4dd4587358e70e71356a753a2d904d96763ac2dd13658738dc393b31d9b05d8ecc274e8b6416e568e56e8b93608
  decide +kernel

theorem part_llrlrllrrlr : start.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrrlrl part_llrlrllrrlrr

theorem part_llrlrllrrl : start.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrrll part_llrlrllrrlr

theorem part_llrlrllrrrl : start.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6336366c66cc3666cc6ce34d9c683a761d3c0e66c6d8ce61d38399cc366c66cc6cd33661acd36698d99b330735639aa1b363366366c66cc39c1ad0d99b31b34d9a86cd8d66b06d8ed707870ec7663b634306b358d9a6cc366c6b3583b1ad86d8ed1e1b01ad8da36c6d06b3668d9ac39b1ce0d9b361b619ad9b0db09b66c35b360bb34766c10d9a6ccc6ccd9986b3668d9ac1ab635c35b361b61c6b66c36c30399cc0d9b61ce1b38e70d99d1b3c079c6c7334e71cc06ad9c723d90766c6c6cc3acd63669ad03ad34d61e38d66cd03ccd8db319d98c738366c6cd8d9a6cd82e64d96a5b203b34d8d987599b07669b3406cd8b64d968d9b16a6cb4359b2d16cd626cd6936c86cd8b5a4d9b16cd880
  decide +kernel

theorem part_llrlrllrrrrll : start.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b34d8d9b1b0b66c6cd84d69b1ad3616cd88d99a5ac9b33662e64366c6c6cd8d85acd8d9b189b3636366c6c2d66ac46b2d4d696b20
  decide +kernel

theorem part_llrlrllrrrrlrll : start.l.l.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d9a6cd1b34d9a0db36359b03ad8d9b0738db03f0f07e3e07d87b0073366c39c6cd834d96cd86cd8d9b06c399b34d9b069b3366c360d9b1b361b36366c16d36359b0d6c9ad1acd5826cd8d9b0d9b1b360cd9b1b361b36359ac1839c6cd879b05b36366c366c6cd82738d9b0dc6cd83366c6cd86cd8d9b061b36366c366c6c2da6b46b61b368e1366c6cd86cd8db05ab4d6366c369b46d080ecd8d9a366c6cd81b59ac6ccd981d9b1acd60f1d86b4d681fcc1f40ec9b1d9361ce1b36366c3366c6635a99c8738d9b0e71b360cd99b361b36366c18e66cd8d9b066cd3669b360c366c6cd86cd8d9b05b3634d9b1b226cd8d9b0d9b1b360b66b100
  decide +kernel

theorem part_llrlrllrrrrlrlr : start.l.l.r.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b9c35b38366c7586cd8eb03cc7986ce38d9c740d9b1d86cd8ec1da6d1b535cc86cda366d406ce366c3671d83b36366c366c6cd803a6c7386cd8ecc36c7606e70d738366c761b363b01d9c6c3b3636366c0d9b1d86cd8ec1d9b1b4da1b36366c00
  decide +kernel

theorem part_llrlrllrrrrlrl : start.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrllrrrrlrll part_llrlrllrrrrlrlr

theorem part_llrlrllrrrrlrr : start.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d3639c3675b0726cecd8d983675ac03b36391d9b1b1b36035b38c7a83b3636366c1d9b1b361b36366c0766c6c6cd83b34d9a366c6cd01e9c7274ce98e70738d366c6cd866cd8d9b0c74ce01d9b1b360ecd8d983cccd980
  decide +kernel

theorem part_llrlrllrrrrlr : start.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrllrrrrlrl part_llrlrllrrrrlrr

theorem part_llrlrllrrrrl : start.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllrrrrll part_llrlrllrrrrlr

theorem part_llrlrllrrrrr : start.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3634d9b1a3666b26cd3690d666ccc6b4d9a836c77383d0d8763b9c3ce077386e7018366c69b3631b3634d9b1a1ccd399a359a9b33641d63b0db1dcc3d0e03671b38366a6b351ad35a1b358e70763b0cec76136cd87366c16d9b0db36086ccd366c68d9a6ccc35a6cd46cd68359ac6cd9b0d6c335b361b6106b4359b31b361cd8e7073e31ec6139d3a21b3366359b34366c7360ec76e1c3b98db031e3b1d841b3635a6c1ce39c39c70ecd86d9b05d9a3b342758ecc2e9d10e6c738738dc1ad9b0d6cd82ecd86b66c13b34766c1758eb0835cc0
  decide +kernel

theorem part_llrlrllrrrr : start.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrllrrrrl part_llrlrllrrrrr

theorem part_llrlrllrrr : start.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrllrrrl part_llrlrllrrrr

theorem part_llrlrllrr : start.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllrrl part_llrlrllrrr

theorem part_llrlrllr : start.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrl part_llrlrllrr

theorem part_llrlrll : start.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlll part_llrlrllr

theorem part_llrlrlrllll : start.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ab6a95a98
  decide +kernel

theorem part_llrlrlrlllrllll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6d4aae555b32b9535515ca6aa2
  decide +kernel

theorem part_llrlrlrlllrlllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab598ae53956a3569a9b4b35359169ab568a6b64ab950
  decide +kernel

theorem part_llrlrlrlllrlllrrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7b0e3c9f1c1d98ecd21d68eb43631e9d0e5a0f1e1f1e0f8f03ce336279c6e1c9cce4683ccd1e66c1ba86cc3c9e707663b34875a3ad0d8c0d669b2b949b62d34ea7564666ca68359ab46b4e55a86ad6468
  decide +kernel

theorem part_llrlrlrlllrlllrrllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7d5a0f83bc37077b06f01e71ce1b31ce39c39c46c3ce39c39b0e71ce1ce383607b31c74c3e71b0e3b2740eb475a8369b61b07c783e3c0ee38d3589e71b8789b8e391a0eccd91e99cc1ba86cc0eeb607d681dee06f603de707b00ece70ec39c7386d81dd873b078dc07663b3603ec38ecd8707d871d9b8381d68f4cd06d8dac360ef0f077b06f01e71ce1c738dc390f4e363c67303b1d81ecc71d30f71b0e3b2740eb475a8369b46c03666cc66a735a2d1e56a4db2b948e393a9d5916361ccce718e4d94d99b319a8db2b65346d9b166c1b1b2795a936cae530e391ac0e7269cd8d2d51cd8d939c8db1b269cd8d21ab64ad4d365b34666b529aa1b548
  decide +kernel

theorem part_llrlrlrlllrlllrrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrlllrlllrrlll part_llrlrlrlllrlllrrllr

theorem part_llrlrlrlllrlllrrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6f9c18d7ce0f9c039d3a361b1d6b0d66cc4f1b487a760f31b9c1ab660dce8e0e71b34d9a1b36a391dac359b310367637306cd5b236479d0e661b8dd0d9c365c8e719ca1b8d66ce0e747334e66c1ada3a839d8d86cd5b236439b635b06cd5b21ce36356c91cdd0d98d9681b2ad4d535b459a6ca9b2b4839761ccd9a3671e393606d34d668ee1a6d1ce3394d0d5aac0
  decide +kernel

theorem part_llrlrlrlllrlllrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrlllrlllrrll part_llrlrlrlllrlllrrlr

theorem part_llrlrlrlllrlllrrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3e30e71b4d1b4e3c6d26d03c6d26c78cd3479d0e718e68e71a6ca73306ad59a0d9b4e5ac1ab58d99ad0e0f68787c70f8f03b4d1d99a6d03ad1e6686c6c8f2791d8eb06eb43341eb360f683e3c1dc781dc6c7272d13ce39c37139c6c72341d99b30f933983750d987c70f8f03b4d1d66c43ad1d686c6c81cb34d95ca4d9ad169cb1d4eac8b365341ad3568d69cab54355ac8d1b39b89b4399f23a760f519a36e20d66a9ad395a435ab5190
  decide +kernel

theorem part_llrlrlrlllrlllrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrlllrlllrrl part_llrlrlrlllrlllrrr

theorem part_llrlrlrlllrlllr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlrlllrlllrl part_llrlrlrlllrlllrr

theorem part_llrlrlrlllrlll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrlrlllrllll part_llrlrlrlllrlllr

theorem part_llrlrlrlllrllrll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrlrlllrllrlrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccf386762763391b8ab654798cec4ee19d88e67519a6ca839d1aad690f5513b1e1b34d4e553b19c9b346cab9506c9b28e99c72acb655ca9266e8ba923d33a4f319e630dcb467a26ce8cd0d69d2e91da760bac4d6b467a206b5a5b34c1d5a96ad4c31ccf386762763346cab654798cec63b86762371d4669b2a0e791aad690f5511cd5d496ca99b65b24d365d24d544d399c72acb655ca92683556ab5236a93b1d86ad2d5a91c99ba3a8a6d2ae54763c3669a9caa76334d9a3655aa0d93653b1d86aad5a91c98e745d496d2a1c6356a755456d54a8
  decide +kernel

theorem part_llrlrlrlllrllrlrr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x75a9339364db2d9a267a4c6b23933596b4d45369572a3ac7a1ccd354e553b19c9b346cab9506c9b29d8ec356a5ab523931ba8ba92da5438b65696e8eaa2b953954536956a8
  decide +kernel

theorem part_llrlrlrlllrllrlr : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlrlllrllrlrl part_llrlrlrlllrllrlrr

theorem part_llrlrlrlllrllrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrlrlllrllrll part_llrlrlrlllrllrlr

theorem part_llrlrlrlllrllrrl : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d66c2d4da963655aa3669ac9b4d8d691a6d29b34d66a2d46ad9a2cd94c339395a6c6d4b394d59163565cad4c55b52a399a6d1b326b34e668d9a1b49aad5a68a6cd364da6c6b234da946acd8d666b0b9356cd16351ccd99a3b0e66cc798364d5a6b45a399a6d1b349b334e668d6686d49accd5a68b0d5a719aacd998c6cb91ad06d1aad56a626ccd66a2d4da968d95a4d99b26d363591c9b529acd9a8b946ad98b4d94d0cda46cb64b54d95a8ea2d3599b2b4d5150
  decide +kernel

theorem part_llrlrlrlllrllrrrllll : start.l.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdc39c6366c6c8f3a1a69d8e4d0dc6d3878e361b36371876ad1ad5a83d0e4f3a86c9a0e66c738d86b546b529b33668cd1b4ad4738d8e71b0d56cb0d96b25399b1ce361b51d4a356c95b28395a5b4ae5318
  decide +kernel
