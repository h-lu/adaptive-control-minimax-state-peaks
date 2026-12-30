module

public import PeakReview.Proofs.MixM4.Part0043

/-! Mixed root 4, leaves 863422 through 883234 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrllrllllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f386730e71e4e0f61d9b036b4b64b66370374e1b54c762cd69b1cb48b6c71b31b3358d66b046ceca5ad5a88766969aad0e639e46d06d99c8ce4d69b45a6cb670db360b916aab65366c6c6cd865cda286b4b6c6c635b22d9c699b34980
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b99cc6b4da1b3631a6ad5356361cad4d58d8eb0371789b2cd8d646d8db035b33936c71b381c6d99a31ccd8e64d8d9b1b361ccd8d9b074d6835a6a5b2d98d99b38239b1b1b26b4d46b36364c3997326c74cdc3a66c35a6b41ab52d9b1b36186cad53656074e8d39c635a6b469ad9935ac8da6d03a7469a6b4d68d35ac9ad91d3a01e334ecd836c71b3876b46c0db334d9c6cc0dd86cd3c1e5a0da6d166b64db22d1ab52d96b31b36135a1b34b4d9b168d9b1b3616c836c6d80
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrllllrll part_llrlrrrlrrlrrllrllllrlr

theorem part_llrlrrrlrrlrrllrllllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9536ad48e59b2d916cce4da69b2d10e71cb5ad3520db355aad21ce37036cce46726d368b4d6c9b645a2d5a9ad358ae50d696d3689ad16cd5a80db4666cdb4386b4d98d69b05b368e6366c6d839b642734da36d26c9cd90ba669ad3a3986e11b52d936c9723999b631b4d684d69ad1acd686cd8b5a6b41ab39968872cd66c6b22db1c731b2d35a135ad8c66cd8e1b38d9b0d9b1b05b368d98d9b1b60e6b46b4d682396b56a273998b64dad368d85c8e666d8c6cd9365a107338e36731c366c6cd1b66c0d6d31acd8d9a6cc0e6c59cd8b0d999b3638726cd398d9b1b360c72db18cb669b34d843969cd9b0ec706d8cdb86366c6cd86cd8d9b01b4da2d36a6d45a1b671b30e6cce366c70366c5a6d356a2d00
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366730d9b1b3698359ac396b1b46d8e35a396c1b34d635b36037319b31b363668d9b1b3606ba4d9b1b34d603ad1b361d68dc1d9b06cda35a71b0d9b1b68d835a6ce072ce6d8763836cc66d8c6cd8d9b0d9b1b3600e59b2c5e36b42cd69ad91626e2ce7162dad1b169ab69356a2d10
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8cda6b35836cd878366cd8c6cdb36035a6b51b35a1b5a8d9b40db499b4cd66b1b50dc86b4da9a39a7835a9ad1ad3a680d5a96ad949ab52d6ca47361ad2b65c9935c99738b6c4d88e6c0d367346d6c386e35b18d9b5b01ad35a35a6b35816cd68d9b4366c6cd839b6826b58e35ac66b691ada60d96c9b2d982d69b46d31ad36968d69b41b84366b1c6cc766c371b0ecd86e3606ccd9b1ad83730d6c6d9b06d8369ad1b369a1b368d9b01b3562d9b1366c5b362369b4366c5b3626d16cd2d9b135c89b2d9b135a2db3626d911b4d7206c6e3598e366359cb1b2c6b3560cdc6c6d86e36361ad364d69b04d9b1d1b646b5b1c1b66c36366d6c06b4cd66c35a9b1b2e4d816d35a36734366d1b360dad1b4d6820
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrllllrrrll part_llrlrrrlrrlrrllrllllrrrlr

theorem part_llrlrrrlrrlrrllrllllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e5a6e38f10cf2c4d9b1b1b61c6d3689b4da366c36cd836369ad1b5a119b2d9362d69ad14d9b1b361b36361b4d685ad366c35b1b360c86d8d3636cd8738738369a5b663623365a6c6cd8dc35a6b41ab4b66c6d861a0eb1d9b06d8d8e9c3b63606b5a6ce3606e3cb1c37506cb371639c59ad935b22d0d66b1ad2da6c4d6830
  decide +kernel

theorem part_llrlrrrlrrlrrllrllllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrllllrrrl part_llrlrrrlrrlrrllrllllrrrr

theorem part_llrlrrrlrrlrrllrllllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrllllrrl part_llrlrrrlrrlrrllrllllrrr

theorem part_llrlrrrlrrlrrllrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrllllrl part_llrlrrrlrrlrrllrllllrr

theorem part_llrlrrrlrrlrrllrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlllll part_llrlrrrlrrlrrllrllllr

theorem part_llrlrrrlrrlrrllrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3369b46a7334359b363360
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1aad536656ce28d9a6e34ccda694366ad46cd5a83635672b46b4d5686cd5a366ad04db1c56cd8ec29b38ad9b1b6146cd9b0d9c33369b361b39b0539b4d686e1a66cd8d66ad0d9b360a1ab54d572a36656ce29b38ad9b1b6141b361b2b4dc568d9b15a6d368ad4355a732b46cad369b15a82399b2acd551ce39c1cce639c6c1b361b3568d9b0d9b1b3609b363668d9b0d8cd9b1ac6cd858d69ad4738d61b368d9b06c66b3568d66c366b46cd82c365b2666cb64b1b4da366c366c6c3668cd9ad1b361b3636160d6999b2d29cd9b0d8d3366c6cd86cd851ce366c6c9b19b36364b0366c36695a9ad35a2b51acad4e5b26cb457286cad35a6b15a8d9acd2b5060
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b473360d8cd66c6cd86b35a366c16366c6cd86b4d68d9b0719b36366c35a6b46cd82c366c5b3626cd8b66c46cd86cd8b66c4d9b16cd889b362d9b1366c5b362366d0d9b16cd89b362d9b118366b4734e61b35a366c1b19b358e59b0d9ac6cd82c6b4d68d9b0d69ab46b4d6836335a6b46cd86ad35a35a6b4161b36366c366c6c363366c6cd86cd8d858d9b1b361ad35a366c1cd86cd86cd8d9b0d69ad1b360b036c39b8569d35a2b46cb69365b48b9356ca6ad945c86e370ad4d69ad15a8d9a6b15a9cb64e5b22b504
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad36364ccd9a6a58d69ad1b3586cd8d9ac199acd6359b0d9b1ad360b0d966c6e1ab3626cd8b66c4e65b2366c366c5b3626cb6443669b36368d9b0ccd9c6b1b3458738d9599b2ac0da36569ce2b46cd8b4d5a9ad1686b4d6568d9aad04
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrlrll part_llrlrrrlrrlrrllrlllrrlrlr

theorem part_llrlrrrlrrlrrllrlllrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab4d5a36c715a9b32b50da6d1ab5356a0cce6b51ad356a14d5a6b46cad4d5a86b35a3569aad4199ad5a8d5a6ad428d5b315b29b4ad9472b694da1b38ad94d95b28d95b29cada50666ad4d5ac356a6b35829ab4e568d9b0d56a6d2b946b4d5a0ccd5a9b361acd63566b414366d3686cd8666cd5a8d9b0a735a6b4370ccd9ab51b36851ab5356a8d9a6ab650d9ad1b35a833356a6b3586b5366b0535a72ad946ad3a5686b4d68d69b2b50719acd63566ad0d66b1ab356828370d59ab1cad395a1ab4e568dc569ce8ad04
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd68d9b0dc6cd82cf1b68535a6b46ab994d6a1b635a6b5059b5a39ad428d9b1ad35a1b3636199ad364d968a6ab66c535a8d6a6b50daa6d46d3683335a9ad46b535a850d9c6c56d3629b6c3633366b46cd851b2d2cd5a5366c6e361cd8d8666b4d98d69b0a0d8d5ab1ab4e5686acd58d5a6cad04
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrlrrl part_llrlrrrlrrlrrllrlllrrlrrr

theorem part_llrlrrrlrrlrrllrlllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrlrl part_llrlrrrlrrlrrllrlllrrlrr

theorem part_llrlrrrlrrlrrllrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrll part_llrlrrrlrrlrrllrlllrrlr

theorem part_llrlrrrlrrlrrllrlllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bb30d8d8e74ecc1c3ae635a1f21d9b0ed360738d87c9d9c1b0dc73c80db361b19b4da366c366c6cd836cd8d9b05b2756a2d06cb936c6c35b19b631b36366c366c6cd806cdb61b18d9b33936c6c06b6b4a4ec5a734d8e6916cd98e36635a5b26b4b711b46b4d68da08d9db0b64d6356cd8d910ed38769c1adad2d911b3680
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b9b1ce0dcb399a19d26cd8d9ccd30d9b1b60366c6b61b361b8d8d9b06cd8b64d96c86d9b136cd88d6a6d0daa6d51b664da0daa6d51b61b36366c0d9b362d916cd56a31b355a8cd9b1c0369b474e1c35b4d2d91ae635a1b33935a6b46b4d83a741ace5a3636b436c70d9b1b1b36361b362d9b11ad358d5a61b36c35a35a6c6b483670d9b1b3661b36361ad356a366c5b26cd8b66c435a6b46cb641ce0372cd99c86cccd993666cd8d9b06ccd9839966ca7334d9b1b23666e301b63a369b43974e81d366cd86cd69ac1b38c6cd3663669835a6d1ad35a1da700
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b65a393969ad35ab0d69b06b63a0e9b686ec1ce3705b3636cd3668366c6c36ce26d91ad998e6ccd06d368d9ad0369c0dc9b66c536706ce70b71365b236cd366c1c6cc6ce359a6b367039c366b61b810d73a46b58b99c9b36370721bb4e0d6d94e40
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrlrll part_llrlrrrlrrlrrllrlllrrrlrlr

theorem part_llrlrrrlrrlrrllrlllrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ceca396cb935a1d731d03ae38799ce1b3981d9c3ae635a03d9c3b630793b39c360f275cc74037a3639c366c6cd83a9b1d361ad35a0e7198eb635a1e706dc6c3656a9c8356a72b474b9c3961da71b387900
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrlrl part_llrlrrrlrrlrrllrlllrrrlrr

theorem part_llrlrrrlrrlrrllrlllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrll part_llrlrrrlrrlrrllrlllrrrlr

theorem part_llrlrrrlrrlrrllrlllrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d6c38d9b1b361b36366c0e6d3a369d036cd86da1b36366c366c6cd81cd69ad86cd366c02e99ba1e31b3698d9e06cd8d9b0d66c6cd81399e316b4d686e9366c6b61b3635b02d9e311e3339a78730d69b361b36366c08d726b46b4d686e8b66b41e3366c66d30db436c6cd8d9b0e6c1b9b026b4d68dac35a6b46b35a0db16b4d686ba66c2d9b103b169cd3639a45b638d98d96d26b46b46b4da09ad6c70d9b1b361b36366c0e6b38d69b40d6cd8d686cd8d9b0d9b1b360735a6b46cd366c02da66da1e8c6cda6367a06cd8d9b0e5a6b46cd811db0b64d635b2d9135a6b46b4d686e8b69ad07a3366c71ad8d836c36c6cd8d9b0d9b3606db020
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad2d3a5a39a74369ad2d1b39c839735b309ae46b4d687639b336439b5ac0b5a6b40db4a66d4b5d23721ad36968e5a7435c9ad1ad35a0359b331ad368e6366b46ce81d3a666d38d0366b46cd86cd8d9b06d9b1b360b64ead4586b4ba35a35cb0d6c9ad1b36835b5a89ad1ad35a1d8e6cb90e75a0b5a6b406ce336c6366c6cd86cd8d9b0396d31ad368e6366b46ce00
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrlll part_llrlrrrlrrlrrllrlllrrrrllr

theorem part_llrlrrrlrrlrrllrlllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b66c363366d1b361b36366c1b66c6cd82d93ab5160d969b6361ad8e36c70d9b1b361b36366c0366db0d8c6d9a365a6d8d80d9b5a5b2472ce66c7348b6c71b31cb4d8d8d69b046e3cd85a6c6b65b221da6c38d9b5a530dc6c0
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrll part_llrlrrrlrrlrrllrlllrrrrlr

theorem part_llrlrrrlrrlrrllrlllrrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b39698dad0db1c366c66cd89b363366c46b4d8d691b36c35a35a69ad20e70d9b1b3661b36361ad35a366969b362d90d69ad1b2d906366e1c6ab55ad06b56c706cd8e66e0daa399b3635b01b4ce636972371c6b0d9b19ad6386cd8b5ac46d3636c3697205ad356b1a35b19b5ac0d9ad1b35b1835672b1b4b4e5a1ab36568d9b169ad8b408
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366b4c366c6d835a6cd8d92cd69a51b34d71a86cd3668d9a6cd0366c6cd86d9b06b36568d69ab435a6b46b4d680e5c96d3365d06e2d9b11ccdc3a355ab35a06d6935b62366c733706d506cd8d68d9b1b360ad69b1b635a1639d15cdc28d99b3166b662c6ccd62b5b3450d9b1b859b635b0db60b1ce2b6d1cd6851b2e4b8d69b1b63616c356a56b34d69b0a06cb9ad84e5b688d726b35a343726e2d9b35846cd720d59cac6cad39b85686acd958d95a6d39a2b500d98
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrllll part_llrlrrrlrrlrrllrlllrrrrrlllr

theorem part_llrlrrrlrrlrrllrlllrrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad8d39ab5836d870d9ad8d46cd9b0dad80e5c9ad1ccd86b62dc4da5b48e6726cd02da6b58d1b4cdb41b368d9b4c1ab3563966b0d66ac6d8b369681396b6386cd8d9b0d9b06e4d9b1b61b8dc06b58cd9b16b58366c6cd86cd8d9b0396b6386cd8d9b0d9b1b36016d4d3748dd18d9b169b5346d34dd035a6cd86ab6366c08
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1acb64e59ad1a366d1aa74d66b40da72d2dc46ce66e1aa0d969ab45a6b4d5a2e46b35a2e7136b16d21ab52b5365b1b33615ca36cc6c5cd89acd68b69b1039c396d89adc46d356b1a1b4e5cd688d9b41acd58d59ab0d59ab1ab365604d66b471ad6c472d5ac706cd8b59ad0dc5a356b1c6cd8b56b4072d35a359ac359ab45b49ad1b4b4d96816b936c5a35ac69b690dc5cdc26b91b362e4d6b1a0d69acd61ab53566ac08
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrllrl part_llrlrrrlrrlrrllrlllrrrrrllrr

theorem part_llrlrrrlrrlrrllrlllrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrlll part_llrlrrrlrrlrrllrlllrrrrrllr

theorem part_llrlrrrlrrlrrllrlllrrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d3a366c738e4e71ce02e6d684dad9a16e2366cd399b071b31ace5a369cce60d69b1ad8e6c0e70d9ac6cd9c1ad34d6c6c1ce04d69b3669b42db11ad9b13c5a1b36cc742d69b62e41ad4d69b0db58366c6cd86cd8d9b039b339986b5366c6c6cd8d81e39acd980d5a67359b06cd8d9ac366c6ce606e5a74366c6cd86cd8d9b008
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d9b0ec38ed18da6e1b686cd8d8369366ccd8c6cd9a6cdc06cd8d86cd8e4d9b18d66c78c6b36383669b31b334d86cd8d8d9ce1b30d9b1b31b61ce035b1ad86cd366730d69a6e3636601b4da0ecc6b366c6cd81b366cd8d86d81d4d733660e9b666c0726b363669366cb4d720d9ad361b6a0da6cd9b11b336b4db00d9c9b34d6c31ad356b461acd9a6d0d6cd1b0d9ae1b4dc06b5a6c4db4e30d726cd8db0e61b4d66c7380390
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrlrll part_llrlrrrlrrlrrllrlllrrrrrlrlr

theorem part_llrlrrrlrrlrrllrlllrrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd6cc2da9b3636366c6cc139735ac235da26b435b3361ccb6366c6c6cd81b635a9ce36399cc05adad135da20da9acd86da86cd8d9b0d9b1b3606da8e366c6cd86cd8d9b01cb933a6b360e674e1b361b36366c0dcb4da1b36366c366c6cd804d6b6272d1ad2cd6b4872d36b585a366c5b49ad06da8e9acd99a0e782d789ad0e6ad61e1b36366c366c6cd81768e9ace66837820
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b399cc6e60dab568366c733706cd8d9b0366cd8d9873339c70d9b1b361b363606d9c35ac6ce36639c738036cd8759b06cd8dc6c366c6cd81b999cc3ad8366c73361b36366c039c35a6b986cd26d639969ae41b5359b0db506d3669ad86cd23999cc66d4d66c06b35a370d66b44da9cdc1b52369b36686d31cda39835a6c6e3b06b4d89ab4d68db1d83569d2d186cd370da6b1b3583669b618d6b1b34d9b06b58c063699ad636731b360e6b68172d39ad9a1721ccd69b36366c1ad69c0b99acd9b1b360db3811ad58d69ad0db54366c6cd86cd8d9b039ad871b36366c366c6cd80d969b2d86cd89b4d59ad41b370d9ac366c6cd81b58d69ad0db54366c6cd86cd8d9b008
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrlrrl part_llrlrrrlrrlrrllrlllrrrrrlrrr

theorem part_llrlrrrlrrlrrllrlllrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrlrl part_llrlrrrlrrlrrllrlllrrrrrlrr

theorem part_llrlrrrlrrlrrllrlllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrll part_llrlrrrlrrlrrllrlllrrrrrlr

theorem part_llrlrrrlrrlrrllrlllrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b66c6c6e0dae46726cd8d9acc366c6d80d9b1ad1b346cd9366866b4b66c4d9b16c89b5a4dad2369366c6cdc30d9b1b49b363660b66cb16cd5689b3562d9b110dad2d91b4da1cb4d69ad1ad35a11ad68d8ec36c70d9b16cd89b2d9b11cce46b635a3666c839366c6d86cd8d86b358d969b362d0d66b1ad060dcb366721b34cd9a4e70d96c9b2c4d9b1b31b366c1ce3670d9b07386cd8b66c4d9b16c8873726ac6cd8d9ab0d9b18b66c5b26cb6440
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b5a9ab514e674c6ba60e59b69b0d8d8dac6c46b98d730366cd8e6746e0761b6cd831b36635b30d9a6cc6cd366366c73035ac6d35b03671acd3667307366b01b8dc1b36719b8635b34d99b0366c6c366c74da1b3626b36371b68359b11b3364d69a8d99b361b2d98d96cc0d99b266ccd9b0c1b670d8db6361b0db1b1ad3639b06d8d8d80da740db4e1d94e706da3669b361b34d9b02ec6e5a136cd36685b236b4d6c19d626cd68e6b58366730e70d69b3361ad8d873810ece98db06e9c6b4e86ce9d01b696c8dc70e5a6e4dc366c35b11cce98d74c075a6b43ad8d6836ce1d94da700
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrrl part_llrlrrrlrrlrrllrlllrrrrrrr

theorem part_llrlrrrlrrlrrllrlllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrrl part_llrlrrrlrrlrrllrlllrrrrrr

theorem part_llrlrrrlrrlrrllrlllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrrl part_llrlrrrlrrlrrllrlllrrrrr

theorem part_llrlrrrlrrlrrllrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrrl part_llrlrrrlrrlrrllrlllrrrr

theorem part_llrlrrrlrrlrrllrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrrl part_llrlrrrlrrlrrllrlllrrr

theorem part_llrlrrrlrrlrrllrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrllrlllrl part_llrlrrrlrrlrrllrlllrr

theorem part_llrlrrrlrrlrrllrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrllrllll part_llrlrrrlrrlrrllrlllr

theorem part_llrlrrrlrrlrrllrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7b1d8763b035b360db634d8da693395a6ca9a3669a7607370e393596ac9acb03cd8d8e70766c6c6d81e66c6cd873398d9b03b36366c39b3600eb6366c366c1d9b0766c6cd86cd8d9b03ad3681e6723d8dc3b1c0ed8d1e6c73803746e859cd68dad0b46cb4d68b4d6a6b61ad35b05c86cd8b366c5a359a5b3636c26b640db1b60
  decide +kernel

theorem part_llrlrrrlrrlrrllrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b368eb43c768363659b139cc6c66d8d89ce71b0e78370db361b11ad1ccb934e9c738758dc1b34365a5b3636c235a1ce3634d9b135a39726c6b49ad07361b2ce9c58b5a5ad3689ad1366c5a5ad2d2233ad1cce70768ecc1b386d9b0d89b3636c359b0d9b1b618d63c99b2b52d9543569aa6b1d60e6c738366c6d85b25b36556a86ab52e118f1d873866cd89aad5363ad0f1d83670d5966c4674e8e634d9b13ad1d68768eb41b8d86e36230
  decide +kernel
