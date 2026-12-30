module

public import PeakReview.Proofs.MixM4.Part0052

/-! Mixed root 4, leaves 1040944 through 1060748 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrlrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b136b36236366b9935a1d5a6ad06c35b3627591a6d9b13ac360b6ce1b16b4d68e71ce1b39c09d2d3a5a3b1d874e84738b9c4e717388d9d386bc61b398d7304d9ac6cd8b66c4e96cd881b362d66b1b36366c1366c5b35b1d08dcc6e616b635cc35b1ad826b4d68e9b361ce106d4da8e56ce89cad9c439c6d4da813b34719b66936a1d938bb1985b2d4d96a39c6c4d9ce398dcc235a6ad1b362d9c4d6ce21b39974c732e640da6c5b989b366c46ad3568d9b135ccb99399732039c6b4da1b39c08
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllrrl part_llrlrrrlrrlrrlrrrllrrr

theorem part_llrlrrrlrrlrrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrllrl part_llrlrrrlrrlrrlrrrllrr

theorem part_llrlrrrlrrlrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlll part_llrlrrrlrrlrrlrrrllr

theorem part_llrlrrrlrrlrrlrrrlrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x72cd9b346b3585b53688b66726d8d8da68d9a6c135a71b1d1ad8d8f06d68ed0e6cd1d6836730e6b46d6c1b363a6cd81ce05b36366c366c6d836c69ad8d46d8d93ad1a1b34d9a369b986b408d6e65274d9a6cd86cd366c0e39b36366c18b6719b31b3636399b1b0435d949cb366cd1ad36686c6d3688b66726cd8d68db1a3669b046ce5b994835a6cc6b4d15b29b38d98d9c6cc2b66c51acd4ad53666cc6ccd9856cd8a1acd2b54d9c6cc6ce3615b3628d5a9b334d98ad6502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ab716c8b66726d9b0db3439c369b5844ecc6b366c6cd81cd66cd366c074d6ccd98376605b398eb470d9ac6dc0dad87366c1d8eb41cf0d86d36b0e9b67039c73c0235d949b66ce0b64dd616c8db26cd8d9b0d9b1b360766b073669b361b34d9b03b35a04369ae5a2d99c9b366d0dd0d9b046cd6d948366c6c57334a736c370ad9b1b36146cb5358b59b1366c5b3626d8b66c45cb4e5a886ab594e656ccd8a35a6cd8ad5a502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlllll part_llrlrrrlrrlrrlrrrlrllllr

theorem part_llrlrrrlrrlrrlrrrlrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0dd986c6cd835a72ab5546b4d686b4d68d69ad02f271b46e361da6c38f2790dc6c1ad365b256b28d69ad0d69ad1ad35a04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllll part_llrlrrrlrrlrrlrrrlrlllr

theorem part_llrlrrrlrrlrrlrrrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cc
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4b56935a6c5b2d935a2363c9e472cd4e4d96729c870d9cad991c6cd8e0d5a5b26cb64d722d9b116cd966ca5b3489b36696cd22d9b10d96c9ad916cb66d1365b2391ae4d68b65ad4d7289b2d91c86c738b66c6365c8e4d9b16cd89ce2d9b11b3836b516b56c8c6bb11c9cad9c4d9c5b3623355aa6cd8b66c46369b945b356b230d9c0d86ccb5a6c4d9c5ad93688d8d69b16b93589ad368b65ce26cb4721b0738b66ac4d973622da6d1366b45ccb9935c89cb66b5116d35c88b66c5b3626cd8b66c45cb65365a89b362d66c4d973622d56cd89ab66c44d5b326b5916d6936c88b5a5ad49ad2d6911365a6d16b535a26b935a2d6c9b2d9116cb64d62d5a6b1366d16cd89cb66c45ad2d6935a5b32220
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x735b1d0d6cd8b64733a70d9d3036c6726cd5ac36b4369b0726cd8d8d9c369b61b98dce06cd8dc6c366c6d3606b4d6c369b6035cc6b40ed386da706db4533966cd8db1b0d9b1b4d83636b1b5a110
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6da9ae514b966cd36c68d9a6c3636a6d113671b36366c1ccd8d9b0e6731b3981d8d9b1b3606d69b360d9a6cd87339399ce039ad35a05b34cd5b1b360dad368366cd31b5a0d9b1ad35a366c6c1b36361ad8d99a6cd8d9835b1ce06d68dad0e6c735b01b3636c6c366c6c366c6d9b0d86cd8dc6c0d9b33661ad3566b008
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b339359ac6cd36706b4d6366c6d8d81ab5395b286d372360d731ad0d9b1b1b386d9b0d8db361b0d9b1b3636c1b36360d9b1b361b5a36c06d368366c6c6d66c1b371b1cccdc06d8d8db66c06cd9c35b30db1b61b3636c1ad8db0d9b1cd80d9b346cd9c1ccd8d6c6c738359b361ce398e67380369d1b363936676306d3a3666cc6ce371b007386cdc8d9b19cccd8d9b0366c6cd9b1836d68d86c6cce70b96ad46b43666cd8586d9b0d8d69b361ad8d836cd86c6c35b1b1ab58d9ad0d9ac6cd81ad8d8dc06d9c36355ad361b2ae0d9b1b636c1b36361b3636cd86d9b0366c736d00390
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrrrllrl part_llrlrrrlrrlrrlrrrlrllrrrllrr

theorem part_llrlrrrlrrlrrlrrrlrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrrrlll part_llrlrrrlrrlrrlrrrlrllrrrllr

theorem part_llrlrrrlrrlrrlrrrlrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b2d2e59b8d8d91c8d9b16ad686cd8b647638e66cd86b66c0eb1acd9b1b360399ad9b0db360736ccd9808d9b1b361b66c1d6a2cd86b5a36d0db46d839b366c1b5ad8e05aea4d75886ecc2dd10369cb4b59b38e446cd8cdb1d86ec1b2a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrrrll part_llrlrrrlrrlrrlrrrlrllrrrlr

theorem part_llrlrrrlrrlrrlrrrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ed8e0dba439da706cd8c3791b1bc8de40dda70f38366e169c9b36366c366c4c1d731ad0e3b361b69c07d89d731ad07936d3680f339c36707c879d1b83ae635a00
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrrrl part_llrlrrrlrrlrrlrrrlrllrrrr

theorem part_llrlrrrlrrlrrlrrrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrrl part_llrlrrrlrrlrrlrrrlrllrrr

theorem part_llrlrrrlrrlrrlrrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrllrl part_llrlrrrlrrlrrlrrrlrllrr

theorem part_llrlrrrlrrlrrlrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlll part_llrlrrrlrrlrrlrrrlrllr

theorem part_llrlrrrlrrlrrlrrrlrlrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b62b4db15a3695a6d8ad0d9b15a9acd62b51ad2b4d9b15a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35b18d9d68366c6d835a6e361ad8c7366c3698758d8f4706d9a3636cd86c36c75a1ad80b66c6cda61b36366c1ad395ca3669b3435a6b46cd3668135a66b691b691b68d68e5ba078ce70d9b0dad8787338733605ad36968da69e4369ad1b3a68356a6b46cd86ae5395ca35a6d0236e19b31b3636366c16ce63a36c70da6c6cd86b35a3609ba4d9b1b361b36366c0dcb69836c6cd8d9b0d9b1b360735a6b46cd8d6c02da7469b368e61b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8d36d23d18d9ad3474ced03c66c6cd86d6c393b470e66c0b5a72d1cd3a1b4d68d9d341ad36366c356a6ad46b4d8137499b52d748dc86cd8d9b0d9b1b3605cb4e8e98d69cb4734e8366c6cd86cd8d9b023c666ce386cd8d9b0d9b1b3605cd38d36734730d9b1b361b36366c09b5c8e39ad8e366c6d06d82d66d38d1b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrlllrrl part_llrlrrrlrrlrrlrrrlrlrlllrrr

theorem part_llrlrrrlrrlrrlrrrlrlrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrlllrl part_llrlrrrlrrlrrlrrrlrlrlllrr

theorem part_llrlrrrlrrlrrlrrrlrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrllll part_llrlrrrlrrlrrlrrrlrlrlllr

theorem part_llrlrrrlrrlrrlrrrlrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x733670ad4d69ad15ca35a6b45b26ad356a2d90d9c6ce15ca72d39a2b651ad35a2d9356a6ad45ad20
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1accdad8372366c6d83b1b5a1cf41b3987366b0db5c0d9cc0b66d1ccdad06cd8db06d8d36cd86b0ec69e30db1a6d9b0d86cec35a04d6ad6386cd8d9b0d9b1b36074d9b1ad86cd8d9b01b5c8d9b1b361b36366c0db49b36366c366c6cd805cb4dad23a635a6b4733a0f19b1b361b634f46399b023a6cd8d9b0d9b1b360787366c6cd83c16cf0cdb18d9b1b1b363609b96d30b66c4e6b6368d9b1ad05b3988e666ccd1b36366c366c6cd810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7356b0f0d9b1b361b36366c0f19b36366c366c6cd80da69b5a86cd8d9b0d9b1b3606d68cd9b1b361b36366c02e5a6d691da31b4d68e99da07336366c3669d8c733604e9b363a366c6d06da1b6a4d9b1b361b36366c0e6b4e35b1b405b69334e969da474c366c6cd86cd8d9b0235cda385b3626b66c6cd86b4d6c0b7311e333671a366c6cd86cd8d9b026cd8b5a6b4366c5b36237368e1d1ad6c6cd86d35a0dcc10
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrllrrrl part_llrlrrrlrrlrrlrrrlrlrllrrrr

theorem part_llrlrrrlrrlrrlrrrlrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrllrrl part_llrlrrrlrrlrrlrrrlrlrllrrr

theorem part_llrlrrrlrrlrrlrrrlrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrllrl part_llrlrrrlrrlrrlrrrlrlrllrr

theorem part_llrlrrrlrrlrrlrrrlrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrlll part_llrlrrrlrrlrrlrrrlrlrllr

theorem part_llrlrrrlrrlrrlrrrlrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1adad1cc5b22d969ad8d68d9a3669b3423671b5b0786d8e1b5a3c367839c36b46d6c1cce6c1b816cd8e6c366c6c35a6b46cd3986cd3668d9b1cc8235b996c91acd9b1b22db866c9b3636399b043766951ab6b46cd85b22d99c9b634d9a366911b8d76520da69b4d15a9b2d98d99b30ae51ab4ad4d99a6ccd15b286ad2b53666cc6ccd15b28d69acd4ad502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b9c52e59b3668d69ac3636a6c44e5b3635a1b36366c366c6cd81cd99b1b33606dad0d9a6cd86cd366c0db34d9a05ad33698db30d9ad31b0dad86d361da3ad0733986d9b0da36cd86d683c76023726d9b382d93b35a16c8e5c9b3636366c10da6b9c5b22e5a6d9b0dad0e70dad1b6111b376520d69a6cd15ad29b363670d9b1b382b66c51ab4d62d9b13665b326ccb645ad35886ad2b5366c6cc6d8d856cd28d69b3352b6502
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrlrl part_llrlrrrlrrlrrlrrrlrlrlrr

theorem part_llrlrrrlrrlrrlrrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrll part_llrlrrrlrrlrrlrrrlrlrlr

theorem part_llrlrrrlrrlrrlrrrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b935ad22e4da9ab651722d6a5b2d926ad4b656ca45cd89ad2b71b14d695b8b71388b9b11396b526d2d6a45b89b2b5a53695ae4c8b7116ae52d5b2c4d6ca5ad622d9b1365b265cd8b66c4d89b2e7138b6696cd89b116cd888
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2ea6e51365b22d69ad45b32e7136716cd889b2da6b9444ec5b395ca26b916b535a8b6716cd89b38b66c44dc5ab94d5cc888e356ce272b66c466ab54d9b16cd889cea2d9ab66461ce1acd8b66c4d9b16cd88b55aa6cd8b66c44d5a9b32d9b116cd9a5b34889ccb5366c5b362336717326cd8b66c4639cae516ad36716cd88c39366c5b3626cd8b66c45b362d9b1366c5b36226ce2d66c4d9c5b3622d9b16cd89b362d9b11118
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b66c4d9b16cd88b5a6b46b4d686b4d68d69ad04d9b16cd89b362d9b119b362d9b1366c5b36223670d9b16cd89b362d9b116b4d68d69ad0d69ad1ad35a09b358b66c4d9b16cd88b66c5b3626cd8b66c444d9b16cd89b362d9b116b4d68d6b0d69ad1acd6826cd8b99366c5b3623366c5b3626cd8b66c445b362d9b1366c5cd88b5a6b46b4d686b4d68d69ad04d9b16cd89b362d9b116cd8b66c4d9b16cd8888c
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38b66c4d9c5b3622d9b16cd89b362d9b113729ae645ccb66c4d996cd88c39c366c5a6cd8b45b362d9366c5b22738b4d9c5c8b59ad45b89b362e6c444d9c5b26cd8b66c45b362d99366c5b36226b4e65ca2e65b26cd8b66c4619b362d366c5a2d9b16c9b362e44d9c5c9ce2e45b362e6c4d9b17362222
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrllrrl part_llrlrrrlrrlrrlrrrlrlrrrllrrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrllrl part_llrlrrrlrrlrrlrrrlrlrrrllrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrlll part_llrlrrrlrrlrrlrrrlrlrrrllr

theorem part_llrlrrrlrrlrrlrrrlrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b356cc8b66b44e716cd88cd6cb16cd626cd8b66c44e65b326d38b69b116cd8b66c4d66b16b36889b35728b5729aad9c44726cd8b366c5a2d9b169b35a2e44e569ccb45aad35a6d16c888cd9b16cd366c3669b3609b362d91c9b362d9a6cd86cd366c1366c5b226cd2d9b136696cd88b59b1ad35a1acd8d69ad04db3626d9b116d536a88d9c36696c9b362e6c45acd8d9b0d69ad1ad35a09b366c5b3622d9aad51118d97626b45ce2d9b135c89cb6d135a2d9b45b356a26cb66c4466cb64d4b65b26ca4d9b16cd89b62d9b11c9b362d9b1366c5b362230d9b45a6d4da8b45cb653696a2d93656e29b4ada645ce226d35a2e4d5ca6ad945b22d5a6a5b26cad993665b322d9b110
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrll part_llrlrrrlrrlrrlrrrlrlrrrlr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b34cd74c6cd836d38366cd31b5835b1b3636366c706b6369a6b4d06d3666b4d8369b3359b01b63b436c6da06cd8d9c6e0d9b1ad368366c6cd8da36b606cd8d69ac6d9b00dad1b35a02d9b3631acd9b3606cd8db06dc34d7386a35a6cd61ad31b4e69acd8369837361a6d9b0d1b34da68d9b1b636c0d9a66cd8c04d6b1c6cd8d6b06cd8d9b0d9b1b36072d6c70d9b1b361b36366c06cd8dc8dacd68399e386ce61d38db1d0d9cc0da66cd8d686cd8d9b0d9b1b36016b358d369ad88e6b61e0da6b358d1ad8ce6ad6039b1c9b6347a339c1cb9c394e5cda1ca39b359a1cc6da8d808
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35c8d6b0e5b36235d319ad35a35ab035a5ad35a1b8bc46e3635b0d6b4d680d66b46cd68db5a06d6399ba06acd96a370dac6e06d3666b58d839ad98369b4e6c1cd6cc06b4d68dc6c35a6d1b8d60e7169cb473706cb4d96c8dc6d80e66b1b5a36c39d81ad63a71ce06cd35b0d69ad1ad35a0d6ac6b36356a6ac00b96e26cd8b46b35a34daa6cd8872e6b44e5b688da6b4d68d06ccd366c6cc2cd669ad3585356cd166ad9a28d66cb471acd9689b58d8dac4366c6c6cd8d859ad363666c29b3636366c6cd82e35a6c6b6366c146cb4d968dc365a6cb44d5a6ccb647386ad3665b2204
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd66c68d9b19ada6366c0d9b1b366c60d9b1cd8d9b0db3606cd8e70762d35a366d1ad35a1ada6b40d9b169b2d1cdc06cd8d68db0d9b1b361b36360d9b1ad1b61cd9369a0da66d686b4d68da6d0da6d1b3606ccd36cc35a6b51ad35a01b66c37360d56b4d872ad9b0366c6cd8e6c1b3635a6b41b36366c6cd86d8d9b0366c6b4d68d69ad800e4d9ae46cd9b186cd8d9b06cab3554d9b1b1b36166b636366c28d9b1b1b3626cb4d96370d969b2c43669b2d92d365b251b9c34dcd86818
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrlllrl part_llrlrrrlrrlrrlrrrlrlrrrrlllrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrllll part_llrlrrrlrrlrrlrrrlrlrrrrlllr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d359ac3743c6366c66d359ac1cd6c3c0e71b1b361b6b0db83c783c786c0b56b1a735b11b5b0e1b4d5ac68d6c6735b01b34e6399b0d66a6b351b70d3c604dd26cd8d6c366c6b60733b47072d5ad1c366c6cd86cd8d9b03749b36366c366c6cd805b6938d356b1a73691b6a38366c6cd87336366c08
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a34d72c6cd88da9acd686da8355c9ad35a391b4d8cdc9acd680d6b1b3635a6b06b58c735ac398735b3439b0db46d81b2d3968d6a6ad46ad5a8365a6cb46359ad1acb58d95acd81acd5a3835b46cd8d8d9ac6cd81ada3706d3666b4d8369cdc00b5c9b362d1acd634da6b621cb6c4d788da6b358d06b36668ae6d14da95b4a35ac66b589cce4366c66cd8d856cd68a6cd366c6c2b669ad36146b4d6335a6b1359ab466b35688136a66b35a3686e91ad35b48da8d6cd88da66b35a3681cce6366c39ad61b873361e38f1c05ad8b4e9ad88e6b627835c9b362d1acd68d39ad8839726c6cd86d2b65356a399c9b3408
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrllrl part_llrlrrrlrrlrrlrrrlrlrrrrllrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrlll part_llrlrrrlrrlrrlrrrlrlrrrrllr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b6cc36e60b5d26bb10dd16cd720d9b8d87366d06cd8e6730d9b1b360763669b361b34d9b01b5a6cd8366c6cd87336399cc0e6cd3668135a72d1ad4d686b4d68d69ad07366c6cd8356b1b36366c366c6cd80eb61b53666c738e602ed1cd99ccd06f04db361da1b36366c366c6cd816d99ac35a6cd8d98d9c6c0ec6d66cd020
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74cd6cd86d9b03a6b666cc0e66d98ecc1bb02d9a66b59b06dc6c36b36606cd8db34d9b01ad98db1b61b398d9b0369ad36366c6cd80d6cc6ccd8e71c7306e635ac6cd8d9b00e9b336c61cd9b4e0738d9b3473366c01367316b4e5a1ba2d9b11ad69ad0ead35a0d9b1b8d86cd8d9b035ccd36c1d6b06cd8d9b0d9b1b36036b276686cd8d9b0d9b1b3606d6c6c3ac366c6cd86cd8d9b008
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrlrll part_llrlrrrlrrlrrlrrrlrlrrrrlrlr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72dab66135c8d69b362d0e5b366c6cc26b6b846bb135a0e9b36398d9b1b381ad6366c6cd86cd8d9b01b5b30e6cd366c6cc05da39acd99b037826d4d9b0db50d9b1b361b36366c0b9cccd9c61ad366c6ce1b36360768e6ccd99a04366c5b26b46d4b5d21ad93968d9b1726b41cbb44d68d69ad0ead9874d99b1b363981ced416bb44d680
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8d66b1cce70d9cc0e6cd9b1ad80ba5ad8e71ce1b39826b9b335b043b1c6cd9b0d6cd817366cd8d9b036b5a7023666b61ad35a1b4d59ad41b3a70d9d38366c6cd81b5366e60db50d9b1b361b36366c06b63635a4d66b935a0e9d1ce1b98ec35b1b981b8d8e9c6d8ec03666d1b66361b359ad07339c399d38366c6cd804d69b62e46b4f1686ce98b5a74b41cd5ad0f0d9b1b361b36366c0b6ad9a1d36669b36366073704d9ad4d686d6ac1b36366c366c6cd817356b43c366c6cd86cd8d9b020
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrlrrl part_llrlrrrlrrlrrlrrrlrlrrrrlrrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrlrl part_llrlrrrlrrlrrlrrrlrlrrrrlrr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrlrlrrrrll part_llrlrrrlrrlrrlrrrlrlrrrrlr

theorem part_llrlrrrlrrlrrlrrrlrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae5a6ce3660d9b19b3625b364d9a3669b3426cd8d9b0d9b1b34d9b0d9a6cd80d9b1ccd86cd82d9b1ad46cd8d9b06cd8d68d9b1b360436d386d9a5b2474b3669b36346cd35a685ab5356a23366726cd9ce0d98d69ab46b4c366c6c10
  decide +kernel
