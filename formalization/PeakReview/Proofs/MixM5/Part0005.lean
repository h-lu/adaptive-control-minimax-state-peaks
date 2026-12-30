module

public import PeakReview.Proofs.MixM5.Part0004

/-! Mixed root 5, leaves 109006 through 130545 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllllrlrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1dd8e1bb4740f4d83699b363b0d8ec761b06cd9b1d8cd80ee938761aec761d8ec1d2ec7603ad8da036c761b1b363b0d86ce6367306cd8d9b0d9b1b36073398d9cc366c738d86f0dc3ac7c1d8f00d9b1b361d366c39c6e3601b8d8e6c3635a761b34d9b03678e1ce0ec786c763b0d86ce6366c0d9b1b361f470dd1ea740e6c1b36366c399b361cce600d9a6b0ec675b1b43b4d81aecc7606d8d6c366c6cd8369b61b36366c0d9b1b361b8dac1b36366c366c0d6c6b61b36366c1b4d8d9b1b3606cd8d9b0d9b1b360d9b1b361b66c018
  decide +kernel

theorem part_lrrrllllllllrlrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8b93a6d1ad8d6c16cdb1b608e73a17626e4da366c6cd82d9ad8d6c10e73a1e1ad8d9b0d9b1b360db1b61ad8d9b0173a369c39ba0d9b1b361b361ad8d9b0d9b1b360235a770bc46b4ed3685d886b71b636c1ce740bc66d8db0d6c6b60e746d8db010
  decide +kernel

theorem part_lrrrllllllllrlrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllllllllrlrlll part_lrrrllllllllrlrllr

theorem part_lrrrllllllllrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6dce8760b969b36c6d82dce84399ce8db1ad8366d36c05d8cdb1b61ad8d9b073a36c6d808da5bc626ec70b73a743b043b1e1bb0db1b360dc6d35b01dc3b0e99d8f0d8ec761b36366c06cd9b1ccd806d36c366c6cd836d1ad8d9b0366c6cd86d9b06b6366c360d6c6b61b36366c1b636c366c6cd81b3636730d9b1cce60d9b1b361b36366c01ad35a39b41ae6da1b8399adb1b60ed3603c6d35b0736d06d35b0d8d9b61b074e8d6c6cd8366d8db0366c6cd86d9b06cd8d9b0d80d9c0
  decide +kernel

theorem part_lrrrllllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllllrlrll part_lrrrllllllllrlrlr

theorem part_lrrrllllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b35a366b0d69cb46b4ec5c835b1ad86cd68d9ad035a762d1ad35a1cda6d82ee1369b1b36366c16cd6c6cd8235b635b05da6c26b366c6cd82d6b635b041b358d9b0d76c6d0f305d8b4ecc5d880d9b1ad86b4f345d235a758b41ad8da359ad1acd606b358d9b0eb63685d989ad9b1ad82ed3684769a2ec4eb63685d988366c6b61ad3b168d69d2d00
  decide +kernel

theorem part_lrrrllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllllrlrl part_lrrrllllllllrlrr

theorem part_lrrrllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllllrll part_lrrrllllllllrlr

theorem part_lrrrllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ace70b9b361b1cd66c1b36139b3985b3636d86ec0d9b1b3608d674e1733635b0d9b1b08e6746d8e1b36366c366c16ad948d99b1b3361b4d8db1b06ad8d99b06e361b36363c74e1b05b363b1b361d8ec0d9b1b360d9b1b361cd8da39a6c09d8cd8d6c366c6c2d9b1b361b36846e3636730e6e61b60f873c1e39c1e63741b3a79c0f31d60dd91d8f300cd95ce290
  decide +kernel

theorem part_lrrrllllllllrrrlrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b35b8f06cda6c6d80db63763c0399cd8dc1dd0ec367386c6e8d81b36366c1ae63c674d8db0366c6cd80d9ccd69b1b60e66b36366c073763b06b6c7601e9d0f3839c6c6c73360f6387986ad9b1b360ed9b00d9b1b361e4e1b636366c3ad87c03b1c6b363b074cec7606cd8d9b1b361b00d9b1b361b36366c1b36366c366c6cd81b36366c366d68366c6cd86d81b398d9a6cd8730e9c6e0d9b1b361b36367380e71ce1e635d07358e6c1b398e71b3839b346cd8d9b00356ccb1b32d366c5874d6ac0
  decide +kernel

theorem part_lrrrllllllllrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74e39b38d86e50e71e38db1b1cd83a787338d8e71b00f3879b60738e3639b61b06d9c366c6c6d81b39c1dc3c35cc6c6e360ed8db07a760738d9b0d8e9b61b0366c6cd8d9b0e603667399c6c36a1e70d9b1c6cd83ce39c1b38e70d9b3603cc6cb66c0ecc79874ea0366c6c6cd86cd8e70d9cd81b2b9c50e9c65b326cd8e70d8b9ad87847338cb99b1a691b53a0
  decide +kernel

theorem part_lrrrllllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrllllllllrrrlrll part_lrrrllllllllrrrlrlr

theorem part_lrrrllllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d33670b66d36c1366c6d66c1b3616d8d6c366c6cd82359ce16cd8e6b360d9b08e671b386cd8d8d9b05cad948ec5c9d368d6c6cd82d9b636c11ce9b42ec4db1aec781b36366c174da35b1b36086ce9b60db0d9b1b361b36366c1b636c366c6cd80ba71b386ce9b41b3636366c366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrllllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllllrrrlrl part_lrrrllllllllrrrlrr

theorem part_lrrrllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllllllrrrll part_lrrrllllllllrrrlr

theorem part_lrrrllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35a359ad0ec9766235a35cc5ba37436366c26b435a6b46b58ec35a1b9d0bb1359ccd8e66c176c6b608f4c5d89ad9b1b0bad8da103ba31769b09ad98bad8da11ae91ba37434d9b0b66c6c6cd84d6aa1d8b4ecc5d235a74b4369b1b36366c16cd9b1b3609ad8da366c6cd82d99b36366c11ab666c2ecd8d6c13666cd85ad9b1b36080
  decide +kernel

theorem part_lrrrllllllllrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1da6d0bcc4d6cd8d6c1769b08ecc5d2769b0bb310dcc6f186cd8d9b05ce8d6c6b609b63b0d8ec761b0d9b1b360b66c6b61b36366c11aec743748d9b1b360b669b36366c13b1d1b1d2d86cd8d9b05ad8da366c6cd820
  decide +kernel

theorem part_lrrrllllllllrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d3b1c6cd8d9b0763c366c6b602d9ad8d9d8ec04d7631b46cd8d9b0d8d9b1ad86c16ccd9b1d8ec3608d9d8ec366c760e9d1d8ec05ec5d8ec1aec609b3366c761b1d3b0d82d6cd8ec66c10ec71b36366c1b743b0d9c6ce1b1b68d81b36366c16b9b1d8399b3636c0d9b1b3609b36366c36366c6cd86c6da361b0e673878e371c0b66c6cd86c6cd8d9b0d86cd8d9b046cd8db0db1b1b360ec6ad8366c2ec71b3635b0763b0ec7606cd8d9b04db1b1b361b1ab6366c1ce3616cd8d6c363b1d86c366c6cd820
  decide +kernel

theorem part_lrrrllllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllllllllrrrrrll part_lrrrllllllllrrrrrlr

theorem part_lrrrllllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72d39d36c17708ec5c9add8e1ae9d02ed3684373a17626d3730e66c738d82dc6d8d6c11ae62dce84d73c1b86cd85b4dcc399b1ce360835a72d1ad3b1686b4dd3685d88f169b8db1ad82dd36840
  decide +kernel

theorem part_lrrrllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrrl part_lrrrllllllllrrrrrr

theorem part_lrrrllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrl part_lrrrllllllllrrrrr

theorem part_lrrrllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllllrrrl part_lrrrllllllllrrrr

theorem part_lrrrllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllllrrl part_lrrrllllllllrrr

theorem part_lrrrllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllrl part_lrrrllllllllrr

theorem part_lrrrllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllll part_lrrrllllllllr

theorem part_lrrrlllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b35a35a6b43696b988d6cd686cb690d69ae6399cc1ad386b4da6b4390f172762e4758bb13b1721ce39b61b683369b368736c1b35a6b4366cd8186b4d68d69ad0d78e19e38eb476086b4b969ac3ad1d8763b066d68ec3b1d830d96c9ccd8b99b10366d1b63678e06d68e1b6369b60e46d8d9ce0d9b1b63c360d6cd1d0da6b61b36366c1d21ae70e6736c36c0dc786d8d8e6c1b6369ad839b68369ad86c6cdb0d80d9b1cacd61b366c0db1b3c70733636d1e1b68d8d9b01acd9b0db03c71d8ec1d8ec3b1d06cd6369ad1b1b36361b06ccd9a356cc1cce70e6730d9b1b360d5b26d402
  decide +kernel

theorem part_lrrrlllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrlrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c6cd835a6b6366c0d69b36366c1ad366c6cd80d9a6cd8d9b06b4d9b1b3606b4d9b1b360d66cd36680d9b1b361b46d9b0da1d8da743b1b06cd8d8d68d9b1b361ae683a6b31d639c036716a6c6cd8b66c4d86cd8d95a9b0369b4d6c1b366d06cdad0d9b06b366c6cd0d9acd60d9acd61b681b34e672366c6cd86b61b66c3687638e906cd3566c359b340
  decide +kernel

theorem part_lrrrlllllllrlrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d6d0ed8366d86b6366c1b68db1b36039ae63673c0736c6bc701b3c70e6768e0d9b1b36366c360d6c6cd86cd8d9b00d6c6cd86cd8d9b06d35b0d9b1b3606cd8d9b0d8d9b1b361b06cd8d8d9b0d9b1b361b36366c0d9b1b1ad1b36366c35b00e95a9cad1b36359b0d6cd82d9b361d84da6c5b3886cd8d5a9ab40f1c6d366d839b681b66d836da0da6b46cd8d9b06b4d6c6cd806b68db360db1b0db361b1b360d6c6cd86cd8d9b06d35b0d9b1b3606cd8d9b0da366c6cd86c06cd8eb19729cad0d66cd80
  decide +kernel

theorem part_lrrrlllllllrlrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllllrlrrlll part_lrrrlllllllrlrrllr

theorem part_lrrrlllllllrlrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b98d9b6c3c0f1c6cd8e6c1cd9b60db60da6b61b1ada3603669acd86d9a0db1ae706cd8dc786d8d8e6c06b66c3839c736c36c1cdb0db0d69b4d9b06cd9ad01b36369ad86c6cdb0d86cd06cd3566c35b341b371e0f1c736c36c0d9b1b35835b34740
  decide +kernel

theorem part_lrrrlllllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllllllrlrrll part_lrrrlllllllrlrrlr

theorem part_lrrrlllllllrlrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd66b0b66b44eb45d88d69b34d9a16cd9b09b5a2eb44366c6cd8d9b06b4d9b1b3606b4db360d69b06a9ad358d9b1b360d69b36366c0d69b36366c1ad36cd039943ac5d89cb46d68bb139721b35a6b4366cd835b1b60d35a6cd36686cd66b06cda36c1a0
  decide +kernel

theorem part_lrrrlllllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d35a366c78e360cd6c6d8d9b04d69b36366c19ad3669b342399cc6e61b36366c36366c6c6cd86c16cd8d9b1ad8ec3609b36366c6cd82d69b36366c10d6c6cd86cd8d9b0726d35b0d6c6cd831b36366c366c6cd83935b1b361b36366c1873636c36369ad1b1ad361b36366c0d9b1b360d9a70f1c6c6d3639b0d86cd8d9b06366c6cd8db0d86cd8d9b06ce1b36366c366c6cd839039b3685cdb09b5a2dad11b366c73360b5ad3684d9b3585b5a21b6369ad82e6b684d9b1ad8d9b05b4da6b608d6c73361b36366c16d35a366c6cd826b4d68d9b1b360b5a6cd8d9b040
  decide +kernel

theorem part_lrrrlllllllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllllrlrrrll part_lrrrlllllllrlrrrlr

theorem part_lrrrlllllllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb4dc5c8e6da16da26d369ad82e6b684399cdb0dc19b6366b60b9b684d9b46b6366c16d8da6b60835a6b472d36c5e21ae62e6736c36c1839b45b6275a2ec46cd9b0b6b44eb45d88736c36d0d69b1b4d833669ad8d9b06b4db1b3606b4d8d69b06a1cce62ec5d89cb43c71b636c16cd9b0db435b1b60c0
  decide +kernel

theorem part_lrrrlllllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllllrlrrrl part_lrrrlllllllrlrrrr

theorem part_lrrrlllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllllrlrrl part_lrrrlllllllrlrrr

theorem part_lrrrlllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllllrlrl part_lrrrlllllllrlrr

theorem part_lrrrlllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllllrll part_lrrrlllllllrlr

theorem part_lrrrlllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8db0d9b1b358369b46d8db0366c6b35a1b3635a6b41b36366c35b36036c6b61b358d9ad06d36c35b1ad81acd68d69d2d0d69cb478b4e6b685b6c20d9ad1b3586b4d68d69cb40366c6b35a1ad1ad35a1b6d0db18db61c86b35a35a72d0da5b761e08d9ad1b35a1ada43a6e61af1c3c71cd9b60e6d806d35b0dd06e8db1b3c70371c02
  decide +kernel

theorem part_lrrrlllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrlllllllrrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36c35b1b360b6c6d35b04db1b361b36366c1a6cdb0d6c6cd82399cd8f07743b0db361b1b3606cd8d9b05ad8e6736370366c6cd82736370d8dad86c6cd86c366c6cd8371c366c736370d86cd8d9b0720d6d1ad8d9b074da6b606b6366c366c6cd8369ad86cd8d9b01cad46cd8d8d9b0d6c73361b36366c0d9b1b1b361b36366c366c6cd80d59b33903c71b4d9ad839b6819ba369b360e6b6c0d6c73361b36366c1b4d6c35b1b360386db0f0db46d8d9b0736d80cd9b61ad8d9b06d8da6b606b6366c366c6cd836c6cd86cd8d9b01b940
  decide +kernel

theorem part_lrrrlllllllrrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x762e4dc6d35b05cdb423d3685d89d3cc3b19b1ce360b71ad8d6c10eda1e1b68d6c6cd839b35b019ad9c3d36c0d9b1b9b06cd86b635b0d9b1b36030d69e2e46b4dd36c17621b37470bb1c6b6c35b1b360e6d35b010
  decide +kernel

theorem part_lrrrlllllllrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllllrrrrlll part_lrrrlllllllrrrrllr

theorem part_lrrrlllllllrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a78b436c5b3d1c2359ad1ad35a1adb10e9b61af1c3c67366d836d806b4d9b0dac1ba36c6cf1c0dad1c0
  decide +kernel

theorem part_lrrrlllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllllllrrrrll part_lrrrlllllllrrrrlr

theorem part_lrrrlllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8e358e6c761ad0d66b46b4e5a0d6c6cd86cd6366b40d69ad1cb4dc5c86b4d68f172736c2dc41b35a35a6b435a6b46b4e5a0366c6d86cd68d9b06e36366c35a6b46cd681ad3b85e23969b69b982ee1073358db1c6b4359ad1ad39681e742ec4dd1b4d9e3816e366b608db98de305e7426e4e36c786cd8e6c1ce9b43b0d9a6c6c6cd80b99cce6c6e0f19ad8ec043746d366c1735b426d35b0d6c6cd834db46d366c11b98dda383b1c6c763b0d9b1b3602e9d1ad8e66c13c71d36370769b60ee83666cd86c6b68d81b36366c6cd86c1b26cf1c3c71b63639b0366c6cd820e5a6db0bc4762e4ed8dc85da6c21b8b939b685b88d9b636c16e7426d35cc366c6cd82d6d1b6366c100
  decide +kernel

theorem part_lrrrlllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllllrrrrl part_lrrrlllllllrrrrr

theorem part_lrrrlllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllrrrl part_lrrrlllllllrrrr

theorem part_lrrrlllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllrrl part_lrrrlllllllrrr

theorem part_lrrrlllllllr : start.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllrl part_lrrrlllllllrr

theorem part_lrrrlllllll : start.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllll part_lrrrlllllllr

theorem part_lrrrllllllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd69b0d6cd0d66b4d86b683ac74758e8365b361d63a3b1d82e9763a11ad374c5b486ccec761d8f0763a3b1d80b67638d8d73046b4d8d74c5b48d9a6cb50d96c74cec62d6c46b4da5b202
  decide +kernel

theorem part_lrrrllllllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d36366c6cd83666cd8d6835a6c6b36366c1b34d9b1ad035ad361d986ad69b0ecd03b4d85d6275b1b42ed344758ba4ecc5d886b6368d9b1b360da6c6cd8d9b0366c6cd86cd8d9b06cd8d68d82da69b36366c1acd9b1b3606b6368d8da6c6c11ad3a5a359ad0d6cd8d6c1d6c6d06d34d8d66c175b1b43b30d9b1d821ad6c6d0ed360d9b1b60bb1762762ec4366c6cd86d1b34d68d86cda366c16b6368d8da6c6c366c6cd823b1d1d8ec16ba626b636359b0d9b1b360b59b1ad86cd8d9b041d2d3a5a359ac366cd8d9b075b1b41b34d8d66c16b64bb135b17620d9b1ad1d98e8ec760ba6763a10ec5d2762e91acd61b34d8d66c366c6cd82d6c761ad8d6c11b3635a3b1d86b63b05d8e8ec6202
  decide +kernel

theorem part_lrrrllllllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllrlll part_lrrrllllllrllr

theorem part_lrrrllllllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd9b1ad0d6d360d9a6cd8d6c1b35a6c0ecc746b69a3ac0d69d2d1ad35a1b62e4d99ad8d6c16b69b423cc5d26b5b1b42ecc41acd6366c35a762e91ad3a5a0762d3b31748d69d2d0d99b36366c1ad9b1ad81ad8da366c6cd83669b36366c05acd9b1b360b5ad8da1369a6cd8d9b05b366c6b60835a6b46b358769b0ec35b3635b0769b02eb1d1d69b0ecc106b358d6c3a5a7698ba46b4d6835b1b46b4d68d66b40d69ad1acd61ad6c6d0bb31366cd8d6c175a6c23a5d2752eb106cd8d68e969d98ba46b4e96802eb1d1ad9a3ac1ae986cd8d68d69ad1acd68369b1ad9b0366c6cd86bb18b691ad8da365a0d99b358d9b06cd6c6d06b4d8da5b3583666b404
  decide +kernel

theorem part_lrrrllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllrll part_lrrrllllllrlr

theorem part_lrrrllllllrrll : start.l.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d68d9b1b360da6c6cd8d9b0366c6cd86ad46b4d68d683669b3635b06b35b1b41ad36366c6cd83669ad680d696d89b3c70b71c6d8ec11b2d93696b9886b4d69ad0b59acd611b4b66b0eb4761b68ec1763a3b361d82365a6b98b74c435a7336399b05acd69ad082
  decide +kernel

theorem part_lrrrllllllrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllrrlrrll : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b5b1b42ed361359b34d9b05ad66c23b4d85d626b5b1b42ed344366c6b61b36366c1ad8da366c6cd81b36366c366c6cd835a6b46cd8d9b016b6368d9b1b360da69b36366c0d9b1b361b36366c1b3635a366c6cd808ec5a75a2ec46b4e9686b366c6cd835b34d6c0d69b36366c1ad36b40b5b3635b0769b06cd366c6cd8359b3635b010dad1b6876385ad66b0b5ad136b45d886b4d9b1b360d69b66835a6c6cd82d66b1b36366c1ad366c6cd81ad36366c11ce362ec71cc4d9b46d86d8ec16cd66b0e6d0db1d820
  decide +kernel

theorem part_lrrrllllllrrlrrlr : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d9ad0b9b61366cd85b5a2359b36366c16b5a6d09b4d69ad0b66b4436c6cd6c1cdb06cd635b1b360d69b05ad8d9b0d9b1b360da6b46b6366c0d9a6cd1b36366c1b3636cd808e676385d68bb13b17621b8e366d87360b69b4d6c1cdb41ad36b4366c10ec761ce16d68ec3b1c26b4dad0d9b0d9b1b60b5a6d9a1b361b3636c11b34b99a4db1d8763a16d8ec3b1d820
  decide +kernel

theorem part_lrrrllllllrrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllllrrlrrll part_lrrrllllllrrlrrlr

theorem part_lrrrllllllrrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0ec5d278b91d2d3b1720d9b1b361acd68d9ac0d9b1b361ad363969b06cd8d9b0d9b1acd80d9b1ad86b35a366c1ad36366c6cd81b36366c3969ac6b358366c6b46cd8d9b00
  decide +kernel

theorem part_lrrrllllllrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllllllrrlrrl part_lrrrllllllrrlrrr

theorem part_lrrrllllllrrlr : start.l.r.r.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllllllrrlrl part_lrrrllllllrrlrr

theorem part_lrrrllllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllllllrrll part_lrrrllllllrrlr

theorem part_lrrrllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cda6d0d6e0da6c6cd8d9b06ccd6c6b40ecd1d86b35b1b435b36036c6b61b36366b06d368d686cd68d66b43696f1c235b361ada41ad8d9b0d9ad1b35a0db1b46b6366c0d9b1b361af31d0b74c46cd8d6c365b202
  decide +kernel

theorem part_lrrrllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b635a366c6cd60da6c6d8d6c0d9b1b361ad3a5a359ad06b635a366b1b3603669b36366c1b35b1b41ad8da366b1b360d9a6cd8d6c0366b46b35a1ad35a35a78b41b36366b0d9ad1acd681cb4e6d85b88ec5c9adb1ad82ed3610f1c74d6d0e6d816cdb1b60b73a136c6b61b36366c16cdb0d6c6cd820d69cb46b4ec5a1ae62e66cd9b439b6041acd68d69ad0d69d8b91ad39d3685d88366b46cd61ad35a35a72d03cc5d2769b0bb311d2d3b3174873a35b1ad82d9b636c1366c6b61b36366c16d368d9b1b3608da69b36366c16cd6c6b609ad8da366c6cd82d99b36366c106b4d68d66b43b85d89b35b1b360b5b63684769b0bb135ad8da1769b0802
  decide +kernel

theorem part_lrrrllllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllrrrl part_lrrrllllllrrrr

theorem part_lrrrllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrrl part_lrrrllllllrrr

theorem part_lrrrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrl part_lrrrllllllrr

theorem part_lrrrllllll : start.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllll part_lrrrllllllr

theorem part_lrrrlllllrlll : start.l.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8d8da6c366c6cd86c6b63b0d86cd8d9b02d9b1b1b4d86cd8d9b0d9b1b3604ec761b1b1b3616cd8d8da6c239c731cc6ce98d9b06cd8d8d9a6b419b2b652366c6c6cd86cd8d9b0d9b1b3606cd34d9b0d99b31b605b3636366c2d9a69b3611b36363568db1b0b656ca4355b2a56cab5528e56a56ca56cab54a6cad94ad512
  decide +kernel

theorem part_lrrrlllllrllr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b39c2dd36c135b4ec1b86cd85b98de30f19b1cf0d8235cc5ae9d836366c2366ce1738d8e6cd8366c26ab654366c7361b36366c1ad8d6c1b3616d8ec366c6cd83b1d86b63b0366c6cd826cd8d9b0d8d6c6cd8366c2d9b1b361b1ad8ec361b36366c11ae9d834d9b0bb1d86c6c6cd846cd8d9b0d8d8d9b0b99b8e1b1b398f1b813655b2a0d695ad54a36a56a6d94ae652b6a512
  decide +kernel

theorem part_lrrrlllllrll : start.l.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlllllrlll part_lrrrlllllrllr

theorem part_lrrrlllllrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d38d9b0e761ad8d9b0366c736c1b361b36399b0d9b1b36036c6e1b36a1b36c366c6cd836c6b60d9b0366c6c6d86cd8d86cad94359b196d6389b4ae51b3358da2dc711b358366c6c6cd86cd8d9b0d9b06cd8d8d6366cd86b41b3636366c366c6c6c1cd9a6c6c35b346ad30db29b41b2b94d8d5635a0
  decide +kernel
