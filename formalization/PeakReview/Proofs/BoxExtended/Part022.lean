module

public import PeakReview.Proofs.BoxExtended.Part021

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7789 leaves, numbered 170637 through 178425 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrrrrrl : extended.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1bc8dcbb10e6dc1dc1b639c6d8dce03b607367383cd839b86cda367386cd9e01b9b01b8d8d9b9c1b39b380ef23836bc46e5d21ce39b8770371b86e36e0dcd80d972e49b398f239c71cdc3707901dca7039c74da1b9c3673839c6d8db0738db1b601dc9b91b97481af135e239749cba4371b86d8dce0d9b39c0738e70db1b9c1b3673601b366e0d6cd839c6c6e370db1b701ada6d1b0366ce706b71b81ce36371b86dc39b80d6d3723600d72e4f1762374ba400
  decide +kernel

theorem pass_lllllrrrrrrrl : extended.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x738e6d837386d86e70d9b8dc039c739b81ce70db0e738738dc73a00e7387386e39c366e1cdb601b636e0d9b3686e371b6039b86e8e9ae40db86cdc6e06e39b1dc0e71cd8d6d80739730d6c72d9c0d6c6cce66c1ab58d9b86738e70e6e001b8e70d9ce0e71ce1b8dc39ad8736c039bc1cdc1b8dc6d8371b8db01b8dc3a6b9874d7301b371b8366e37039c73635b60738e6c6b6c035b1cb6c706d8e66d8e06ccd9b0d9ce1c738e70d9cf00e66cd86ce70d8e71ce1b39c000
  decide +kernel

theorem pass_lllllrrrrrrrr : extended.l.l.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b371e0e71b8dc0f1d86cdc78db80ee3607636c36738ec781ae71e4f200
  decide +kernel

theorem pass_lllllrrrrrrr : extended.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.r.r pass_lllllrrrrrrrl pass_lllllrrrrrrrr

theorem pass_lllllrrrrrr : extended.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r.r pass_lllllrrrrrrl pass_lllllrrrrrrr

theorem pass_lllllrrrrr : extended.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r.r pass_lllllrrrrrl pass_lllllrrrrrr

theorem pass_lllllrrrr : extended.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r.r pass_lllllrrrrl pass_lllllrrrrr

theorem pass_lllllrrr : extended.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.r pass_lllllrrrl pass_lllllrrrr

theorem pass_lllllrr : extended.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r pass_lllllrrl pass_lllllrrr

theorem pass_lllllr : extended.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r pass_lllllrl pass_lllllrr

theorem pass_lllll : extended.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllrl : extended.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1fce11e83ce0e71be8f41738dae706d6dc380f380de4b9c6ec361e4079c0dd1a7a5a3a8e5ad8b4750b5b11cb5b16872e5b8dc1e70366cd69cb9035cb71a31d83669b362e91cba5a1d8e36c70e6c66b688db61ba1ad9c3b0ec41daa1b3b156a88dda986c7533c71d3b0d1e43cab543a40f2672dd13c86ce9560
  decide +kernel

theorem pass_llllrrl : extended.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7d84fb08ece176709ec2d9b37284366cd5a8ab5ab150
  decide +kernel

theorem pass_llllrrrl : extended.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8bb139c6ce9ae416ce55ca88ec78749e5c8f8b90d69b2d91ad39c5b882d9cab10e71b5a3a72e41d874d6cd88dae90e5b89b2da6d11cbce136c5b35cc20c74d8d69b2dc435a6b1cb64d9683b0d957362a6cab66c544738e9cbc46e5c839b0eb471ae93b85e674235b1cba41e0d6c9b2da46b4d97321e2db1365b88db16d89b62db10761ad8ab54d9ad855ad9c2a20
  decide +kernel

theorem pass_llllrrrrll : extended.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6f8dc6e0f380de71bcc37701e700f385ce3791ba0f381b8db439c78c738d9c1e70e3b270db1d68734db00e71b66c3733980e9adc1e70d9b8f407339c70d9b0f1a6738d4f1ac1cb98e5c81bb0de7035b1b3706b670f1c7339c0079c2e5c9e7036b986c6cd8d9ab0d91cb74687790e71b8d63c6b40dadca0d9b94731a37731c1bb06d8d6ae50e600
  decide +kernel

theorem pass_llllrrrrlrl : extended.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce39cf3839c1b791b03be17c23792d0371e1b371ba0ec1e3c39ce39c1b66c0369cc6cdc366c1cdc366e0e70da6e36586d366a1b360735b0e9cce60ed1e86e8ed06d8d87635a36cd0dc6ac78d60d9cc6b901b370d8d9b86cdc0dc6e1b58e6b06cd86b4d6a39837387361b39c371cdc07368f439b46ce8366c3669b8d1cae71a1ad35a00deb11b9721b8d8e6e1b360ece0dca6c58f27a38db1e06d9b072b36356a98d4366d8d6d071b2c6cd8da6d86d366a0f383671980
  decide +kernel

theorem pass_llllrrrrlrr : extended.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e4ecdc1e706f0e6737039c738e6d803a7747c0f383c71ce6c3a1e3c39ae7075c00
  decide +kernel

theorem pass_llllrrrrlr : extended.l.l.l.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.r.r.r.r.l.r pass_llllrrrrlrl pass_llllrrrrlrr

theorem pass_llllrrrrl : extended.l.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.r.r.r.r.l pass_llllrrrrll pass_llllrrrrlr

theorem pass_llllrrrrr : extended.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7bce0f1d8dc3b8736078f0f8f81b3707ad1d9b039c6cdc00767c2ec58f6176366ab543c403f8f07c7a0738f2733987ce1399e8e03b5b0dad803b3974d9b0d1d900
  decide +kernel

theorem pass_llllrrrr : extended.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.r.r.r.r pass_llllrrrrl pass_llllrrrrr

theorem pass_llllrrr : extended.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.r.r.r pass_llllrrrl pass_llllrrrr

theorem pass_llllrr : extended.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : extended.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : extended.l.l.l.l.ok :=
  Task.join extended.l.l.l.l pass_lllll pass_llllr

theorem pass_lllr : extended.l.l.l.r.ok := by
  apply Task.checked _ 0x1fd1e0f380f839c399d9b82d9f139788f6274bb107703e61e1ce5c972e939720db03a5d98e874ba907e461b9c7e48f05d2e923792c0
  decide +kernel

theorem pass_lll : extended.l.l.l.ok :=
  Task.join extended.l.l.l pass_llll pass_lllr

theorem pass_llrlllllll : extended.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrllllllrl : extended.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad36b1ad74b1874d6c1d74e8ccc3ad07d8e27943cc275b30eb60b3b27458d74c761d8e1ccd8e66b0d6c6b6072bd11ab366726b435575883c566b1ad33a60eb4d6699cc3a743f15134d66cc6b35875689d62875a0f31d10
  decide +kernel

theorem pass_llrllllllrrlll : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1dd29d68ac3b342
  decide +kernel

theorem pass_llrllllllrrllrll : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x75a6b63b0da70d69ad61b4da0e71e3c0d69ad1acd98d6874e3b1c06b4d99b1ad8d6871aad381ecd1d98575a3ad0a3d63c2bad1d685075a3ad09ad356b4d68729b0d69cce0f4e8ad1e9d15a0eb475a10
  decide +kernel

theorem pass_llrllllllrrllrlrll : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a6b4d6874e3a46c35a6b4d69ad0e718d83d98ecc2b47cc745683ad1d684
  decide +kernel

theorem pass_llrllllllrrllrlrlr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad37899d35a3a743479633566b4d686b371b01ae674e86366b568e06b4e9d1d3874d6c3a76066b4d68d6cc6b90ec78435a72ce9d1d3a0cd69ad1ad35a1ca0768ed0ed1da06ccd98d99b30d66cc6b3660ece1d9875a3ac035a6b6635b4c35b1ae60d69b9d18cd69a9ad35a186b4d9ad303b471da3b0366726cce46b366359b307663ac3ac75803eb51d6875a3ad06758eb0eb1d60c3d68f43d133ac758758eb060af3361d9b051fa2b3a7476261d9ac15d9a3b34283ad1d684
  decide +kernel

theorem pass_llrllllllrrllrlrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.l pass_llrllllllrrllrlrll pass_llrllllllrrllrlrlr

theorem pass_llrllllllrrllrlrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrllllllrrllrlr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r pass_llrllllllrrllrlrl pass_llrllllllrrllrlrr

theorem pass_llrllllllrrllrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l pass_llrllllllrrllrll pass_llrllllllrrllrlr

theorem pass_llrllllllrrllrrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7a9ad69874ec1d6a3d066b3698d66cc3ac7583ad1d610f4e8bd1335c9ad1d3a1ca0b3ad38766163b1d1d26b5c98bb11b1b334e5a3665b3236716b2686e9633566b4d46ae606e96335672b51aa35d3a0738cf47834d699d3a1ca3d1e1d2d1ad91d3a356356cd03666cc6b4cd99c06b95c93d48e9d0eb6661db01cd68cd936668d69b1b6a31b33660d697266c753386b358757266c3b300
  decide +kernel

theorem pass_llrllllllrrllrrrll : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad4d5a8d666ccc6cd836366ad4e9d070d6ac72cd4d9b071b68c397389b1b2d69ad0d86cb9c4d8d6b4d6870366c6b361d8f0763c26ce9d11b4d5a366c7343966cdc366c0daad6906b3635a3c70cd8d59b4d1d946c1d9b1ce1d38763b09ae943ccd8e70ec744d80
  decide +kernel

theorem pass_llrllllllrrllrrrlrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ace71ad31e8f06399ba35a743a6c735a0f339035ad33a639c31ae966e8dc183acce9d87387a3c1ce21d6ccf1c340
  decide +kernel

theorem pass_llrllllllrrllrrrlrrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad35cc35a6b983ad61d6b03c71366cc6ce47663b30758eb08ec6d1d8d686b66cd1c35cc35b631d81b36369d1b4c1cb6396b0d99c9cce43671b31b3346ccd9c3666cc03a761d3a1d6c3d07389ae4d68f2743ac74474d68e743cc761d8e83669b360d6b1ad61cb4d686b334d66b1ad00
  decide +kernel
