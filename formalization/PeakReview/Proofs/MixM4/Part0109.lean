module

public import PeakReview.Proofs.MixM4.Part0108

/-! Mixed root 4, leaves 2140441 through 2160141 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrrrlllrrrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d36636c68dcc74d83674c7360d9b19b3626b98d98d9ce1c86b634d9b18e9b386b6366035a6d0d6c66cd8c763670d6c721d3936c68db3874e606cab95399b19b3630d9b19b329b3639366c606cc8d9c6d986ccd8d61b366c3666cd8d81b3670e66ccd836c6b981d8d9b0d7386cd83a6cd876366c0e9b1d8d86cd8d6cd8366c6c6b406cb6935c874d98db1cc366c6b66c1b363635a0d9b1b1b36363586cd9b0d9c6cd8d80d9b386ce1b39c3661e6371b0d6ce1b36076366c35cc6ce0e9b361d8d9b00e5b26b40
  decide +kernel

theorem part_lrrrllrrrrlllrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllrrrrlllrrrll part_lrrrllrrrrlllrrrlr

theorem part_lrrrllrrrrlllrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cda370d9c366e1b3361b6366cc1b4d730e6d036c6b61ad0d731b36c1b4d6c1b36c3706ce6399b61b36360d9b1b8d86b98d9b3806b935a0d7315b3670a6d8b5cc51b62b6c536c56d8a1b366c3671b60d731b367038d9cc5ccdb09ad8b6738446cd9c2e66d84d6c5b39c22d6c5b36709b62d9b113671b61b6361b3670d99b336071ccdb0d9c6c36731b366c0a0
  decide +kernel

theorem part_lrrrllrrrrlllrrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d9b38366d839b46e0e731ccd9b0d9c6c1b370d99b0db1b3660365b26b90e66c6d8d86cd98e66cd81ae6366ce0da6b60734db1a3b1d3439cc6ccdb0d9b1b01cb64d6839b61b86cc6cd9b0d9c6d60d731b367036c6cd9c1b4db01b36366ad0db1ad81ae6366cd8369b60da6d87383666c6b1b35a1ccd99b0d9b1b6681ccd99b0d9b1b660d9cc6cd9b00d6c6cd86b40
  decide +kernel

theorem part_lrrrllrrrrlllrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrrrlllrrrrl part_lrrrllrrrrlllrrrrr

theorem part_lrrrllrrrrlllrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrrrlllrrrl part_lrrrllrrrrlllrrrr

theorem part_lrrrllrrrrlllrr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrllrrrrlllrrl part_lrrrllrrrrlllrrr

theorem part_lrrrllrrrrlllr : start.l.r.r.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrllrrrrlllrl part_lrrrllrrrrlllrr

theorem part_lrrrllrrrrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrllrrrrllll part_lrrrllrrrrlllr

theorem part_lrrrllrrrrllrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrrllrllrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b360d99b1b36366c0d9b361b3666c0e66b361b38d9b1ac1b98d9b380eb1b8d86b66c366c1b3366366c6cd8366c6cd86c1b36366c365a35b361b2d90d99b1b36366c1b36366366c6cd80366ad1acd956a1cb64366c6cd1ad1ad68d686ce3666cc366c6cd8d9b01b36366c6cd835a6b1ad9b0366cd8733666c06e70e71b8366cd86ce0e6ce1d8e60f31b8d86b670d9b06cd8d9b0d6cd8366c6cd86b4072d935a0
  decide +kernel

theorem part_lrrrllrrrrllrllrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x76366c35cc6cc39b361d8d9b03a6cd86d8e61b36366c6cd83669b1ad9b00e71b4d86cd86ce39b0d986b66c39b1ce0e66cd86e3606b670e71b0e66cd86cd83cc73639c1ad9c371b00d6c9ad0d731b386cd8d1d366c3b1cc1d8d9c35b1c8e6cd8763660738dc3366c4e66cd86cd8738e70e439c7361cc738d8c6b9c371b0d9b386ce01ad35a0
  decide +kernel

theorem part_lrrrllrrrrllrllrll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllrrrrllrllrlll part_lrrrllrrrrllrllrllr

theorem part_lrrrllrrrrllrllrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b366c3670e66e1a3b1b8d86b636703731b8d86cd9c367074e71b0dcc6cd80e6c6e1a6e3626cd8d9b0d9c39b1b8721b36366d0d98e6c6e18e66b361ce361b38d9ac366c035a6d0d9b19b389b36398d9b186cdc34d9b18ec6cd86b6341b38b5366c6732366c5b389b38e6c398dc6c606d3837276346cd9b0d69b336606cd358d9b1b360d9b1b346b4366cd86cd99ac06d8db1c36c730e6c3b1b6361ae70d9c1d3981b36366ac35c87398e6398e6ce1d8d1b363666cc366c6c0d9b1a6ce31cd3986d8dc70d9b1cc3731cd035a6b40
  decide +kernel

theorem part_lrrrllrrrrllrllrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllrrrrllrllrll part_lrrrllrrrrllrllrlr

theorem part_lrrrllrrrrllrllrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3670d9b360db1ad836c6ce61cda0d9b1ac6b46b35a1b38d9b1ac366c6cd8d9b01b36366c6cc359b1ad0d9b38733666c0366c6cd586b66c0e71b61ce361b398d9ce06cd9c366ce0db1ad81d8e636c636ce1d30e9cc7631b36366c6b0d9b1ad01ad935a0db1b61ce1ce8c6ce3669ac366c6cd8d9a0d9b386cd9b0366ce1ccd66c1b635cc06cd8d9ab0d6c6cd81b398d9b38369b60db1b61ce0d66c6b46d635a1ccd66c39c6ccd606ce3669ac366c6b668366ce1b366c035b1b361b4db00
  decide +kernel

theorem part_lrrrllrrrrllrllrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce366c39c6c36731b39c0d9b386cd9c1b636c0ec6ce1b634766c3a73074d9c3b1a3671b363586cd8d6b40366c6cd5a1ae439c9b39c366c1b36c366c36731b3981d8d36c63731cc3a731d8c79c3981ad935a0d6c6ce61ce1b636c3706b36366c6cd835a6b1b0e6c6cd9b03671b34d61b36366c6cd06d8d9b3806cd8d9ab435b1b3606cd9b0d9b38371b60d6c6ce61cdb039a731b359ac366c6c1b3635a36c6b4366cd873359b00d6c6cd86d35b00
  decide +kernel

theorem part_lrrrllrrrrllrllrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllrrrrllrllrrl part_lrrrllrrrrllrllrrr

theorem part_lrrrllrrrrllrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllrrrrllrllrl part_lrrrllrrrrllrllrr

theorem part_lrrrllrrrrllrll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllrrrrllrlll part_lrrrllrrrrllrllr

theorem part_lrrrllrrrrllrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrrllrlrrlll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce366c6b0d9c6cd8d9b036cd86cd9b0366ce1ccd9b0763730366c6cd86b66c1b36366c365b21b3366366c6cd83666cc6cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0359b1b36366c1b3358d9b1b3600d66cab51ab4dc715b2a1b358d9aad40d66c6cd8d9b06cd358d9b1b3606cd99b0d9c6ccd60738d9a6c3671b36366835b386cd9b01d68dc6c35acd86ce0d9b1b361b36366c1b36366c368366c6cd86cb91b36366c365b21b363668d9b1b360d9b1b361b36366c01b358d9aad0d6c6cd80
  decide +kernel

theorem part_lrrrllrrrrllrlrrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c6cd8366c6c6b66c0e66ccd86ce366c6b0399acd86ce366c6b06b98d9b380db386e361b359b0d9b06cd8d9b0d99a366c6cd86ccd981b36366c3968d69b2e4366c6c6cd8d9b06cd8d9b0d9b1b3600d9ab46b3956a1cb643a6cd86e63986cd8d9b1b360d9a6c6cd8d9b01acd8d9b1b360d9b1ac6b4399acd86ce366c6cc06b66c366c6e0e66b4d8738d83b31b3639c1ad9b0e71b036cc6e361b366c366c1d371b0ecc6cd806cb64d720
  decide +kernel

theorem part_lrrrllrrrrllrlrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrllrrrrllrlrrlll part_lrrrllrrrrllrlrrllr

theorem part_lrrrllrrrrllrlrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d99b30d99b31b36366c0db1b60d9c6ccd61b36366c6cd81b8db039c9d8d1b363666cc359ac6d9a06cd8d9b0d6cd8366c6cd86b4366c6ccd986cd8d9a6cd00d66ad1ab4dc6572a1b358d9ad03666cc6d9b06cd8d9b0d86cd9b0d9acd81b336366c6cd8366c6cc6cd8d9b0366b46cd9b01d8d9c36b1cc39a3b1b8e1b58e61b3366366c6cd83666cc6c06cd6366ad0d6c6cd80
  decide +kernel

theorem part_lrrrllrrrrllrlrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x766366c35b361b360d9b1b346cd8d9b06cd8d9b0d68366c6cd1ad1b36366c39686cd8d9b1b360d99b1b36366c03666cd3661b4db0e6c1b36366c6cd839b1b076366d86d836cd86cd8db01ad66c366c7383666cd8d61ce3703a6cd8e706d9a39c6e00d9b1b3561ae435b38738dc1b366c366c1ce71b0ec6cd81e6366c35b386cd8366c6cd1ad9b06cd8d9b0e5a06b3635b1ad8366c369ac6cda1b30d6cd86cdb0e6c1b366c39c6c0d9c6cd8d68738d86cd8db1ad0d9b06d9a369b46cd8366b361cd8e7006b935a0
  decide +kernel

theorem part_lrrrllrrrrllrlrrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllrrrrllrlrrlrl part_lrrrllrrrrllrlrrlrr

theorem part_lrrrllrrrrllrlrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllrrrrllrlrrll part_lrrrllrrrrllrlrrlr

theorem part_lrrrllrrrrllrlrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8d9b30da6d8366d8738366c6cd8d9b06cd3635a1ccd66c3671b363581ccd66c3671b36358367386cd9c0366c6cd86d8d6c0d9b361b38d9a6c1b6366cc1ae6366ce0da6d81d8d36c6366c6cd8d9b06cd3635b360366c6b66c1b36358d6873359b0d9c6cd8d601b635b0e6d0399b361738d69b09b366c2e66cd846cd9c2e66cd84d9b385b367086b36366c6cd82d9a6b1b36366c1366c6cd8d9b05acd8d9b1b3608d9b1b36366c16b36366c6cd826ce366c6cd0b66c6cd8d9b041ccd66c2d9c6cd3584d9b36173366c2366cd85ccd66c26cd9c2d9b3843669b1b36366c1b3636635b3606ce3669ac366c6cd8d9a071b36366c6cd8359b1b36366c0e66b361ce3669b0380
  decide +kernel

theorem part_lrrrllrrrrllrlrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0e66ccd836c6b9836c6cd98736c0d9b1b361ad1ad9b0e5a1b36366c6cd83666c6cd8d9b01b36366c6cd8366c6c6b66c0e66b361b38d9b1ac0366c6cd61b635b0366c6cd8d9a1acd8d686cd9c366b3606cd9b0d9c6cd35836c6ce606e6366c36738730e6ce1d8d83a6c6e6346cd8d9b1b360d9a6c6b66c01ad8d9b0d9b6036c6b9873874db0e1b36366c6cd83666c6cd8d9b036c6cd9b0399b34d86ce366c6b0736366cd806cd6366ad0d6c6cd81b3670d9b360d9b60db1ae61cda0d9b1b31b66c1b36366c35a1b359ac366c6ccd981b36366c6cd83666c6cd8d9b0366cd8733666c035b1b361b4db00
  decide +kernel

theorem part_lrrrllrrrrllrlrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllrrrrllrlrrrl part_lrrrllrrrrllrlrrrr

theorem part_lrrrllrrrrllrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrrrrllrlrrl part_lrrrllrrrrllrlrrr

theorem part_lrrrllrrrrllrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrrrrllrlrl part_lrrrllrrrrllrlrr

theorem part_lrrrllrrrrllrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllrrrrllrll part_lrrrllrrrrllrlr

theorem part_lrrrllrrrrllrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrrllrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd5a359b32d436b1ad682ba6b5873a14d9b16a6e363366c46cd8b66c4e6738726e36306ad366c5aa355a9b8d8cd9b106a6b3996a3569b362e64365acd56830d969b362d991b32d4d9b19b3621ace568d66ce2e64166cd5a359b32d436b1ad6829ccd8cd9b18d731b386ce70e436731cc6cd8c76366c35cc6ce0366572a736370cdc6c61b36336653671cd86cc738dc303664d956a6cd8cd9b11b363366536731cc6cd8c1ab4d956a8e55a9b36336541ca0
  decide +kernel

theorem part_lrrrllrrrrllrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x732d4d9b19ce2366c67327634db183569b38b51cab5366c66ce20e5359ab46b4d9686b5a359ab414e9a6d8c798e61cd3b18f31c1b363366c4db1cc6cd8c366c69b3631d3670db1a06b935a1b8cd4e6730e99b8c7398356a6cd8ce646ce2d4d6c66cd8c0d69b036c66b631b98ec61cd3b18f31cc1b362e54d9b1a6cd8c366c66ce29d8e635b1a06e389ccb536c66c8db19aa734e983566ce2d4732d4d9b1738834c74e6366cd873366c0e66cd8738db06b98d9ce03b1b386b6346d9b0e9cc1d398ec68ece1cd0365b26b90d9cc74e1ce6366ce1b3606cd8cd9c4e9cc6d8c3b1c9b631b663a681ae4d680
  decide +kernel

theorem part_lrrrllrrrrllrrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllrrrrllrrlrl part_lrrrllrrrrllrrlrr

theorem part_lrrrllrrrrllrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrrrllrrll part_lrrrllrrrrllrrlr

theorem part_lrrrllrrrrllrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrrllrrrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b363366c4d731b386ce70e435b1c9b3631d8d9b0d6c6cc0d956a9ce363366c46cd8b654e673869ce3630365366572a73363366c61b363366536731c9b36341ab4d9572a355a9b362d9941ca3b1b361ae636707366c3b1b36074d8ec6c366c6cd8d9b06cd363581b38da6c3670d9b1cd87235b361b363707335a6c39c6c0d6ce1b361ccd9b0d9c1e639c6c35b386cd806b935a1ae63670d9ce1c8ec6e361ae6366c0ec6cd86b98d987366c3b1b36039c6e19b8d8c6ce369b0d9b0d9b1cd86cc1b38e6c3939c6e18d6ce1ce361ccd9b0d9b00d69b40
  decide +kernel

theorem part_lrrrllrrrrllrrrrlr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b362d539c6e19b362366c5b3627339c3939c6c60d5a6cd8b546ab5366c5b2a0d3569b362d51cab5366c5b3621b3568d66ab5068e71b361b386ce39b0e46b670e6c738399b361b8d81ad9c371b0d9b361b383b1ce361ae70d9b01cd8e70ce71b1366c6b1ad8d6c1b361b6368da6d0d90d9b1cd87273639c31b38d9b1ad0e71b0d9b1b635b06cd806b4da1ce370cd9b1399b361b361b38e6c390e673872738d8c6b9c371b0d9b386cd80d9b16a9b368e70cdc6c61b8d8cd9b1366c6cda1b273639c3035a6c0
  decide +kernel

theorem part_lrrrllrrrrllrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllrrrrllrrrrll part_lrrrllrrrrllrrrrlr

theorem part_lrrrllrrrrllrrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b38d8d9b0d9b3873366c0d9b387336c1b635cc0ec6cc6b6346d9b0e9cc1cd3a68e9cd0365b26b439a7631e639a1ce6399b361b38db01b363366c63b1b386b6390ec726b6346d9c3a7301ad935a0d731b366c1b4db06d36c3706ccd8d636cd1ad0e66ccd86cd8d9b1b340e66ccd86cd8db341ae6366cd806cd6366ad0e5b3606ce35a6c366c6b0d9b31b366c0d9b31ccd9b06d8d6c0ec6ce1ad8d1b663a6c1cd3b1a3666cd8d86cd8d6cd80365b3586b40
  decide +kernel

theorem part_lrrrllrrrrllrrrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8d98d6c68db3874e60e69d8c76368366c66cd89ae63670d9ce1c86b639366c63b1b361ad8d980d726b4366c66cd8c7636636c68763935b18db31d341b362e54d9b19b362366c66cd89b398e4d9b181ad360d9b1b363586b363586cd9c399acd81b3670d99ad360db1ae6076366c35cc6cc36cd87636703a731d8d86ce366c6cc3666c6b66c01b358d9ab435c87398ec6366c6cd35a1b36358366c6d686d8d61b366c399b36035cc6ce1b370d1d366c36c6ce0763670d6c730e6cd87636700e5b26b40
  decide +kernel

theorem part_lrrrllrrrrllrrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrrrllrrrrrl part_lrrrllrrrrllrrrrrr

theorem part_lrrrllrrrrllrrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrrrllrrrrl part_lrrrllrrrrllrrrrr

theorem part_lrrrllrrrrllrrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrllrrrrllrrrl part_lrrrllrrrrllrrrr

theorem part_lrrrllrrrrllrr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllrrrrllrrl part_lrrrllrrrrllrrr

theorem part_lrrrllrrrrllr : start.l.r.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrllrrrrllrl part_lrrrllrrrrllrr

theorem part_lrrrllrrrrll : start.l.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrllrrrrlll part_lrrrllrrrrllr

theorem part_lrrrllrrrrlrllll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrrlrlllrll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce62d9b6136c5b3622d6c5b39c26d8b6c44e66d86d8d86cd9c366cd815b36c2d9c6c4d9ce173366c22366e1b361b6366c15b39c2d9b136c5ad889b636366c366cd87336c0ad9c6c6cd86cd9c399b6050db15b629cae9472ba5356a1ccd9b0ae66cd85366cd856cd9b0a366cd856cd9b0a7662b6cc506b98ad7314e95d28e95d29ab50e66cd85ce3626b9c2d9ce116cd9b0b99b613a5b6220
  decide +kernel

theorem part_lrrrllrrrrlrlllrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b635b0e6c39b46c3671b3361b36361b39c366cd81b3670e66cd836c6b980e6d1b0d9cc6cdb06d8db06d8d9b0d9b41cb9399b361b38d83671b1b6361b3670d9b3601b383673856ce70a6d8b5b146ce62b67314db15b62873366c3671b34d8367386cd9c0b99b3615ce359b0a6cd9c2e66cd8506ce62d9ce136c5b622d9cc56ce629b62b6c50e71b61b38d86ce70d9b38173366c3671b0d9cc6cd9c0a0
  decide +kernel

theorem part_lrrrllrrrrlrlllrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllrrrrlrlllrll part_lrrrllrrrrlrlllrlr

theorem part_lrrrllrrrrlrlllrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cada5395ca395ca6ad435b15b398a6d8adb146d8ad6c536c56d8a0d96d89ad16cadb14d5ca1b36366c369b60adb16cd89b2db110d5a9ac6b4d86d2b6c5395ca395d29ab506ad4d68d5a9b0db15b629cae51d2ba5356a0395ca6b51ab5361b62b6c53a574a3a57629ab5072b94d5a8d5a9b0db16cd89cba45b62db135a21b36366c356a6c6cd8366c6cd86ad4d8d69b00
  decide +kernel

theorem part_lrrrllrrrrlrlllr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllrrrrlrlllrl part_lrrrllrrrrlrlllrr

theorem part_lrrrllrrrrlrlll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllrrrrlrllll part_lrrrllrrrrlrlllr

theorem part_lrrrllrrrrlrllrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrrlrllrrll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b62b6c536c56d8a36c56d8a762bb14366ce15b366c29b3670ad9b3851b39c2b66ce14d9ce15b3670a0d6c56ce629b62b5b146d8ad6c536c56d8a1b366c2e71b61367385ccd9b08b67385ccdb09b362d9ce110db15b629d2ba51cae535a1b3670ad9b3614e66cd8573366c28d6ce15ad9c29b662b6cc506d8adb14e5728e5729ab50d9b3615ccd9b0a6cd9b0ad9b36146b670ad6ce14ecc5766280
  decide +kernel

theorem part_lrrrllrrrrlrllrrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce62b66ce14db16ce628d6c56ce629b62b5b14399b361b38db06cd9c366cd8173366c2b99b3614d9b385ccd9b0a0d9b385ccd9b09ad8b673116ce62b66ce14d7315b398a1b38db0d9b1b0d9b3873366c0b99b361b38d86ce70d9b36050d7315b398a6d8b5cc51b62b6c536c56d8a1ccd9b0b9c6b361399b36173366c2399b3615ccd9b0a6cd9b0b99b36141b398ad9cc536c5ad8a36c56b98a6d8adb14399b361738d66c26cd9b0b99b3611ccd9b0ae66cd85366ce173366c280
  decide +kernel

theorem part_lrrrllrrrrlrllrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrrrlrllrrll part_lrrrllrrrrlrllrrlr

theorem part_lrrrllrrrrlrllrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ae5356a356a6b43695b629b2b69472b694e5728395ca6ae51ab94d5a86d8ad6c536c56d8a36c56d8a6cada5035a6cd8d9b06cdb1b6072b65395ca395ca6b41ab53635a6c3656d29cae51cae5356a035a6c6cd872b94e5728d5ca6b41ab535a35a6c3656d29cae51cae5356a06d336366c35a6c6ce98366c6cd86ad4d8d9b00
  decide +kernel

theorem part_lrrrllrrrrlrllrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllrrrrlrllrrl part_lrrrllrrrrlrllrrr

theorem part_lrrrllrrrrlrllr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllrrrrlrllrl part_lrrrllrrrrlrllrr

theorem part_lrrrllrrrrlrll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrllrrrrlrlll part_lrrrllrrrrlrllr

theorem part_lrrrllrrrrlrlrll : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrllrrrrlrlrlrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0da6d8369b61b839cc6cd9b0e66d81b3670e66c35b1b39c0365b26b64366c69b36366c1b36366c36c6d81cce639cc39ca6cdc366c0736362366d86c6e31b366c399b360db1b39836c6cd9873681b36366c35c86b6366c366d8369b61b83671b1b361b366c399b606cd9b0e71b0d6c6ce6035b26b40db1b3986cdb07368d86e3636c4d9b31b3360d9b31ccd86d35cc06c99b370d9b0db1b360db1b361b36c0e5729b38d8d91b8d8d9366cc7336c03670c6b62d9b84d96b622db15ae629b4adb14366d86ce361ad8d9b3815b398b99b135b16ce622366ce1ccd86d8d6c16ce62d9b136c5b3621b3636366b4366ce1ccdb02e66d86d8d86b6366ce0460
  decide +kernel
