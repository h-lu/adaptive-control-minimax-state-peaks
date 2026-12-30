module

public import PeakReview.Proofs.MixM4.Part0099

/-! Mixed root 4, leaves 1963460 through 1983400 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrrrlrrrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3568d66ab50e5b30cdac6b5a1ce16371b172a6d36c366d0ce6c73861ce370b66535b1ad86d8db06c9b4db0e6c306ad366572a355a9b368dc33665069ab4dc6c5ca8e55a9ce370cd994366ad1ace55a830d5a6cab546ad4d9b16ca86d38dac7066b395a359b38b9436b1ad682c73639c339c6c4d9b1b361ad8d6c1b386d8d6c369b60c369b1cd8673639c31b36366c6cd8366c35a6c6d8d6c1b3603655aa6d8db0d9b4339b1b861b38ad9535b1ad86d8db066d36c39b43035366572a6cda39c339c6e186e363366536c6d1b36866cda39c306ad366572a355a9b8d8ad9941a0
  decide +kernel

theorem part_lrrrlllrrrlrrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllrrrlrrrrrl part_lrrrlllrrrlrrrrrr

theorem part_lrrrlllrrrlrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrrrlrrrrl part_lrrrlllrrrlrrrrr

theorem part_lrrrlllrrrlrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrrrlrrrl part_lrrrlllrrrlrrrr

theorem part_lrrrlllrrrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllrrrlrrl part_lrrrlllrrrlrrr

theorem part_lrrrlllrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrrrlrl part_lrrrlllrrrlrr

theorem part_lrrrlllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrll part_lrrrlllrrrlr

theorem part_lrrrlllrrrrllllllll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d636d83374639ad8d874db1b41db0ed81d99a3b36366c0f1e80d69b361b35b072c6cd68d9b0d86b358d9b360d6c6cd86c366cc6cd86d6c3606cd8d9b0d9b1b0d9b86e0d9b1b361b36366c1b3360d5b36361b36366c366c1b334d9b1b360d9b1b361b601b32ce56366d1b1a6d8d8c3665b6389ac6cd8d8d35a366cd86cd86c03b61d6c1ce876668db0c76366c36c6cd83b361d9b039b36366c1d8d6c6d81d6d0ecd806cd8d8cd996366c6d86cd86d8d8c366c6cd86cd9b072d1b366c36c361b3366366cd836cd86e0d9b31b35a1b3603566a6cd8cd586ce2ce56366b46c69b38b00
  decide +kernel

theorem part_lrrrlllrrrrlllllllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x75a366cd86cd836cd1b36360eb4d9b0766c6cd80e6cd8d9c366c6c1d6366c6cd86b4d9b01db343ab66c0366c6c6b1b636361ad8d9b1b0da6d1b63606ccd36c68d9b1cd872c3a6cd346da366c6c0371c59b32c6cd9b0d8d36c7161cda362d371b168d9b1b361cd872d1b36366c39b0d606ad3568db0d5ca6ae51b3580d9b8736361b38d61cd9b1b60ec6d8da06d9a369b61b6c0d9b8736c360ecd98d9b341cd9b31b3601b2b4d6366c6c6cd8d839b1b86b472cd86b4d6c366c6c35a6d86b01cad4e56a35ac3665b29b8e2d9c46cd9a0d9b1d1ab4d5a8db00
  decide +kernel

theorem part_lrrrlllrrrrlllllll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllrrrrllllllll part_lrrrlllrrrrlllllllr

theorem part_lrrrlllrrrrllllllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9c639b361d8d9b035b46b6361b4d8db1b076c6d0e6d3603566b1b363366c61b3633958d9b1b361b36380d66b1b61cacd536659cac1b363366c740d96d8d9c365c86ce36368ec6cd86d8d9b01e59a8d65b36339581ad8e359ac74396b620eb61d9c1b1e3e0dc1ce70d9cc3cc760e9b361d8d9b0766c3b3601b36339c6366c731ce30db1b619b8d8c6d8db0db1b0db1b1b380d69ccb46acd4d9b19b38c079c3b0f1c3b361d9b06c366c6cc74d86e3670dc7383ce1d80d5a733351cacd5366c66ce306cd8e35a6ad00
  decide +kernel

theorem part_lrrrlllrrrrllllll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlllrrrrlllllll part_lrrrlllrrrrllllllr

theorem part_lrrrlllrrrrlllllrll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6adb36366c366cd81d4d9b361b3681ab669b30d669b36366c0738e366366c6cd8366c6cd86d8d9b03b3391b66c6e301b34d9b0d9ad87360d9b1b61cd8dc0eb1b366c366b41da366d1b6035b363661b36366c35b1b3606ccd366cd8366c6cd86cd9b01cd9b1b361b36366c0eb1b36366c369b36003d3b3433c475a366b61cd836d1cd8dc0d99b31cd9b06cd36639c0e6cd8d9b0d6c6cd81d635b1ad86cd6c06ad366c6cd83666cc6cd8d9b00db1b1b8d86ccb86d8db1b0d9b1b381b366366b4366cd86d8366b1b61b36360eb46b4d9b0d9ad81b66c366b46d800
  decide +kernel

theorem part_lrrrlllrrrrlllllrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ceb0ccecd366c1d9b1ce078f6075b343b39c0e7580db1b1b4da1b86cd8d9b0e1ab669b30d6c6b61b0d99a6cd9b06da3606ccdb1b60db1ce0d9b1b361b83b331b36366c35b1b3606b66c6b0db1ad86e01b8d8b36716366cd86cda1b1b35a363439b46c5b361b8d8b61b36366c366c6cd8396e0d9b1b361ad366c1b00
  decide +kernel

theorem part_lrrrlllrrrrlllllrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1af6876c1b874eccd0c3666cd8d9b06d8db0e706b4d8db1ad836d1b81d6366c6cd86cd8d9b036ccd986cd8d9b0d9b1b3601d99a35b1ad8736c0d6b63586d8db0e7039b36366c366c6cd81d98d9b1b361ad8d9b006cd8d9b0d6c6b60d8d9b46c5b0d9b1b361b36366c1b66c3706cd8d9b0d9b360e58366c6cd86cd8d9b06b9c1b635b0db1b60db06cce6366c6cd8366c6cd86cdc0d9b1b31b36366c1b366c39c00
  decide +kernel

theorem part_lrrrlllrrrrlllllrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrrrrlllllrlrl part_lrrrlllrrrrlllllrlrr

theorem part_lrrrlllrrrrlllllrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllrrrrlllllrll part_lrrrlllrrrrlllllrlr

theorem part_lrrrlllrrrrlllllrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7745a3b1cd8dc1d8dc6c1db1b0ece0735b1b361b35b03a9b35b0e6c0d669b36366c1b33663701b363670d9c730db1b361ae39c0d9b1b61b36361b63636c6c1d8d9ad1b60db1b63600de38ce9da186b63670d9c730ece1ce60ed1b3636c1ad8db1b076c6e0ee3603999b31ccd3661b363670d9b18d6c6cd86ce39c00
  decide +kernel

theorem part_lrrrlllrrrrlllllrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7536c33713b6361d369b07b0ed81d69b360ecd35b03780d9b46cd86c6cd8db0c6cd366c366d1b0d9b1b61b63606cd8d9c35a6cd8366c369ad86cda1b0dacd986cd8d9b0da6cd81acd9b30da6cd86c06ccb39536c6c66cd8c366b46c69b8e2c6cd9b0d9b0d6366c6d8680eb61d9b06c78f60e1d8d9b0f23b361d9b039b36370771c1db0ecd806d8d8ce54db1b1b386cd8c366d1b3619b8d8b1b358d9b0db46c366c6d86cd80d56a72ad46ccb39536c6c66ccb00
  decide +kernel

theorem part_lrrrlllrrrrlllllrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllrrrrlllllrrl part_lrrrlllrrrrlllllrrr

theorem part_lrrrlllrrrrlllllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllrrrrlllllrl part_lrrrlllrrrrlllllrr

theorem part_lrrrlllrrrrlllll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrlllrrrrllllll part_lrrrlllrrrrlllllr

theorem part_lrrrlllrrrrllllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1aecece1c78f81db0ea37807679c397b0e01f1636f0cd981de3d837437860ece71bc1e8e3903740
  decide +kernel

theorem part_lrrrlllrrrrllll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllrrrrlllll part_lrrrlllrrrrllllr

theorem part_lrrrlllrrrrlllrlll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x78d99a6cd8d9b03d35b3603ab4783666cc736613666e319ac6cd8d366c6d8359b07332d366c726b41ab562357663c26cd8d366c6cd836c69b360da6b366c1b3639366c6d80d9b1b26cd8d1b64d9b1b20d999b3310
  decide +kernel

theorem part_lrrrlllrrrrlllrllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b668e9b360ec766c0db3347683599b3584d5ca6c6cccdb1b186cacd99a686b523b1b361b6366c1d9b0ecd81d366c6c3b1b636c0eb61d9b01b363366c635a6ce1ce36703666cd86cc6cdb0d99b3601ad34d9b19ab0e5729b1b36370cdb1b18366c71ab536039d6199d63b09b334d98db1b1b30d5a6b31b63636c6c0d9c69b8c6b4d9b1a0d56b311e38ce9d618e6ce1ce70763b06d99b360f36c0366c66cd8c6cd8dc6c366c6ce06cd68e6c366c39b1b61b0d9a6cd86cdb0db06cd8db0e6d1b01ad34d999ccc35a5b1b3366c3600
  decide +kernel

theorem part_lrrrlllrrrrlllrll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrrrrlllrlll part_lrrrlllrrrrlllrllr

theorem part_lrrrlllrrrrlllrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x76c993c9b638e46b6c6c36c6d874e81b363639366c6cdc1ada3b601b36364d9b19b21ce33358d9a69b4d8d08d6ae6c36669ce0e7583a9b66c1c1ab69b60e71ce0d9a7361ce3703a9b36366c366c6cd81d9a35b1b361b4d6c03b31b4da39c1d9a39c7381b363670e761b8366c6cd86b6c36d80371c5b361b8e2e706cd9b0d9b0d9b361cd8366d1b61cda3606d334e668e71b16ce60d999c9b636391b36366369b0db1b61b360036c9ab66c6cd81b8764c74d9b1b1c8eccd8d426ccd9366cd8366c6cc6cd83ac7666836cd8dc61b2cd9b1b3701b83ac6cd8d9b0db1b07666b0d9b1b361b636c0766c6cd1b366c0e6ccd9b0d9b3601d366c6c6c8eccd1b36366c36c6c0d99a6c9b363670e6c00
  decide +kernel

theorem part_lrrrlllrrrrlllrlrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b666cc6d9b06cd8d98e707668db33606b366c6c3666cc6cd8d9b039d681ad366366c6cd836cc7367039b31b636c6c1b3634d9b1b00f3a334736c6e0ec6e360d9b33661b3636cd80d9b1b31cd9b06cd8d9b0e7606d99ac356ccd980d9c6ce1ce39878e70dc7306b4db0e6c6e0da6c6d8d839b63687636c6c00
  decide +kernel

theorem part_lrrrlllrrrrlllrlrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ecc6b61c73a8c356cd8d986cd8d9b0d6c6cd81b334d9b360d6c6cd86d6c07366c6cd86cd8d9b03b346cd8d9b0da6cd807666366c6cd86d8d836cd8d986cd8d9b0d9b1b36036cd8d9b0d9b1b075366c6cd86cd8d9b006cd6c366366366d1b361a366cc6cc6d36c361b358d9b0d9ad1b0366c69b36366c1b8cd9b06cb4d9a6cd8366c69b3636c00e59d66d83b4d8363d1db06e06b366366b4366b61b0d9ad1b361b6360db361ad8d9b0d9ad81ab66c366b61cd80d999b36366c1b36366c36b606ccd98d6c6cd836c6d86c1d4d9b1b361b36366c0eccd1b36366c35b1b3600d9b1b619b32c6cd8db0d9b0db1b1b381ad8d9b0d9ad8358d9b361b61a3669b31b366c1ad8d9b0d86cd9b0d9b4366c00
  decide +kernel

theorem part_lrrrlllrrrrlllrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrrrrlllrlrrl part_lrrrlllrrrrlllrlrrr

theorem part_lrrrlllrrrrlllrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrrrrlllrlrl part_lrrrlllrrrrlllrlrr

theorem part_lrrrlllrrrrlllrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrrrrlllrll part_lrrrlllrrrrlllrlr

theorem part_lrrrlllrrrrlllrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1de326adb36366c39d81e760c1b1d930
  decide +kernel

theorem part_lrrrlllrrrrlllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrrrrlllrl part_lrrrlllrrrrlllrr

theorem part_lrrrlllrrrrlll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrrllll part_lrrrlllrrrrlllr

theorem part_lrrrlllrrrrllrlll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb935a366c3cb3586b4b9c6c6b1cb41ce3a9d41d8d5ab439d0f11bb238dc70d9a0e7646c6e361b8d8dc61cb939721b2b635b0d9a7386da370738d8d60e66c6d86cad91ad9a369b1ce0d67361cd8e700d5ccb46b6686b4d63665b326d36035a72b51ab4d996ca1b636b074db0dd03cb926e2d9b1ce361cbc41bb321cda3706e370e74700
  decide +kernel

theorem part_lrrrlllrrrrllrllrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cbb361e43b38791ec3ad80ed8d61acbb1b361b6035ad1b586b4d68dac1d3a36c6d80f26f2706f21cd8dc1d4dac3674c0f61d6c1d3acc1d3b0c7639c7383c733c0e6cd8da6d076366c73603a7339c1d3673075b343b39c01b38b36658d9b1b361b1b3639c38366c71b38b1b3366c371b0d9b1b361b03569b2b946cd9a1b2b4e5639c6c5b61b362d807670e3b9875b03b61d9c1bd036c5e71b83c87670ec3b34e6c1e71ce00e566b1b8d8b367161b32ce5639c73871b8d8b06ad68d6b0d69cad46b5a00
  decide +kernel

theorem part_lrrrlllrrrrllrllrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x793764e0d9d4ec83a9b5a1b8738dc0e5c9cb90ee361e475a6cd83cd8e701e67383b8e0f5875cc06d8b5b1b6361b6435c6e386d876366c7360ec738d8072b354dc7166ce2c36659cac6cd8db0e371b16c0d5ad1d1ad395a8d6b01bb8e1c3c979a6e0ec83b6277276036b46d86ae56a35ac1d33ad1d00
  decide +kernel

theorem part_lrrrlllrrrrllrllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrrrrllrllrl part_lrrrlllrrrrllrllrr

theorem part_lrrrlllrrrrllrll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllrrrrllrlll part_lrrrlllrrrrllrllr

theorem part_lrrrlllrrrrllrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7b0e3363c9ce1e69cf20ece0799b360f23b3b176638738ec780766f200
  decide +kernel

theorem part_lrrrlllrrrrllrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlllrrrrllrll part_lrrrlllrrrrllrlr

theorem part_lrrrlllrrrrllrrll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9a6cc3ad0d366376646c6cd8366a6ce43669b1b38d1ad366366c6d3607334d8d69b3341acd589ad35a3b0d6a70e51cad36366c6ce1b38c371b1b1cad1b4d8d9b1b0da6c6d8d80dad1b61ab35c99b0366b46b4e57286d3686e3035b1ad8d61d6869b346b3647334e71b0da6d0da6ad9a1b334d9b1b035a6cc74e668359aac4d96b49b51ad4da1ca0
  decide +kernel

theorem part_lrrrlllrrrrllrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x78eb60de8363571d35a135a69ace366586b359c1b4e23b361d9c1ec3ad81e8eb60d872b4d63b1b361ae3670366ae1e8d66cd806b4ce56a6c35a69b2b65360db1b61ad936c035d68f427334d98e71cc6cd83726d8e346b6c6c366d87380d69b31d36668355a6ce34da11d3b30cce9cce61d399cc1d6cc3b39c075a3ad83a7980d9b1c6cd8e1b336c6d839c738366c6cd86cd81b36366c366c70ecc6cda39c1ad9b0e71b01cae5358da6d1ce1c6e362d8356c96b46ccd39c738369c00
  decide +kernel

theorem part_lrrrlllrrrrllrrlrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7b0eb60dd43a76618e9b363661ad9a366c6d81d9a6cc3b36366c06e8e669ce3983b4d5b3600d9b1b361c6cd8dc31b36366c366c6cd836d86c366c6cd86d35b06cd81b38e63668d9b1ce1c3599b36361b636c3986cd8d8d6c6b60da6d86e01b32cd958d9b61b1a6d8e2c356c96c6ce34d9b1b83980ecd366c1d9b1cd81e8ed81ec3ad839d981b4e70e6c6c3671b8e0e9b36366c1da366c6d80ecd1b3636c1ae70e6c6e0759ac6cd6c0e9b370d9b006ce2cd99636c6d86cdb06c6cda36c30e71b871b38b1b636c36c6d839c6e0da6d86d3686d03959a9b32ce561b2b3958e71b169b38b00
  decide +kernel

theorem part_lrrrlllrrrrllrrlrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x76366c3c6ce0f339c1d39c7380ecd1d366c1ec3ad80d971ad86cce6399b0e66c6cd81ab939c3a6b61b34d9b00d66a6ccb39586acd6366c71b32c1ad68db0d6a6d0365d366c3b21d9c38ecd8766c0796c6b435b16cd8e66c396d01ad68db0d69ad1ad60e9c6d8db00
  decide +kernel

theorem part_lrrrlllrrrrllrrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrrrrllrrlrrl part_lrrrlllrrrrllrrlrrr

theorem part_lrrrlllrrrrllrrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlllrrrrllrrlrl part_lrrrlllrrrrllrrlrr

theorem part_lrrrlllrrrrllrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrrrrllrrll part_lrrrlllrrrrllrrlr

theorem part_lrrrlllrrrrllrrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ec3d83a760e9d18e9e9c3c3474de46cd81f47c1b1e31b3ac23ce3d1e0f61c68dd93874eb36401e74668ecce75840
  decide +kernel

theorem part_lrrrlllrrrrllrr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlllrrrrllrrl part_lrrrlllrrrrllrrr

theorem part_lrrrlllrrrrllr : start.l.r.r.r.l.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlllrrrrllrl part_lrrrlllrrrrllrr

theorem part_lrrrlllrrrrll : start.l.r.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrrlll part_lrrrlllrrrrllr

theorem part_lrrrlllrrrrlrllll : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d4d5b360b5b24b66c7363987635a6c1b6366c36c1d356c3d0e6d1d03965b363661b38ce58e7386ce607568d56ccd606d2d9b1c35b21d93b34d83d3a0e761e11ce39c3b1d86e0d9a7386cd8d9a3a7035a6b46cb4d99a86b635a6b40d9b1ce1d3639c1ab6366c6cd81acd8d69ad0d6c80
  decide +kernel

theorem part_lrrrlllrrrrlrlllr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74e39c3cc761e38365b361ad363a6c0d69ad1ad35686b58d66b40f3872e707b21d6356b43c83745a738d8e71b06b4d68d66c7360d9b1ad35a06ccd98d9b1ce360d9b1ad35a1ad8d9b00eb61d9b06c7b0ed837078e70d723cc760e9b361d8d9b076c3b3806ce3353671a7330db1b19b3631b6363670d9b1cc0d69ab46ad4d9c66a0764e3c760ecd8791bc0d9734d86e4bce1d80d69ab472ad4d9c673306b4cd6c7406d99cec30d71cc7334798e6876366c35b1b383b361d9c06ccd359b0d9c727331ae398e6680f16738d8f1c6c1acd8d9b0d9c731ccd1ce639a0d69ad1b3353666c00
  decide +kernel

theorem part_lrrrlllrrrrlrlll : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrrrrlrllll part_lrrrlllrrrrlrlllr

theorem part_lrrrlllrrrrlrllr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x78b4e58f96897a75a09e5a6c7b1c3978e80ecf903b666cc1d9ad371c00
  decide +kernel

theorem part_lrrrlllrrrrlrll : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllrrrrlrlll part_lrrrlllrrrrlrllr

theorem part_lrrrlllrrrrlrlrll : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd366366c36731b3473639b0356b46ad3669ac0d66b46b4d5a1ad90d56cd1b3358e69b075356b41b2d66b435a0e71b1d8e8d86cd36366c7381acd63569acd0d6c6b3581ccd8e71b8366c6cd398366c6b35a1cd6c036c6cd86b636707670f381d3668db1b360ecd1d9b01accd998d9a6cd0d9cc6c6b635b01ab4d99728d59a9b34cd9c60d9b16b506ce398e718e731cd835b1b361b363670766c39b380d5a6ccd986ce3358e71cc738c0d69ad1ab4d5a86cb66c6078f0dc3b1b618db1b61d3a1b5b0ed80d9c69ccc6ce398e6686cd366366c723669b31b3636701ab4d5a8d696b6340ec761b1dc3b0e741b4d8e70e731cd8763b01b2d4d99a8d9c67331b38e639c6835a6b1ad3996a00
  decide +kernel

theorem part_lrrrlllrrrrlrlrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e8b3b361d9b06f07b0ed839d0366c6d86d8d86d8d8d9c1b6c39b1b8366c6d8d81b36366b4369b361b60d9ac6cd86cda360eb46b6366c366b606d9b0d9b361b3601b36336718d9b1b31b36390d9b1b619b63631b3636c39b1b0db1b1b38037871ceb0c766c3a6ce0f8760ecd8766c1e3c06cd8e4d9b18d9b1b386cd8e60d9b1b61b361b63636706b6c366c6d8369b61b6360356a6ce33991b363395371b1b31b36300eb1cda6c3a6ce0e9d0eb6368736c6c1b666c366ccd980d9c731ccd1cd8e6c1b3636c6c366c6ce0e6ce1e367006ec6d866e88f1cc6cd1e63cc1d36c6c3b1b383ce1e606ccd63669b0d9c731ccd1e3670d9cc00
  decide +kernel

theorem part_lrrrlllrrrrlrlrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e3c370d98e6c7361d8e87670e7383c780e667327334d986cd8d9366c68d9b1b386cd8e606ad3568e65a9b38ce640ec761b1db0eb8361cd36639c39cc7361d8ec06ad359a36719cc9b38d399835a6b46b4d5a03cec3347398d9a3a743a6cd878d9c1d8e8359a6cd8738e6399a39b1b3406dc71b30d66c7386ce63668f31d06b4d6359a6b3600
  decide +kernel

theorem part_lrrrlllrrrrlrlrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrrrrlrlrlrl part_lrrrlllrrrrlrlrlrr

theorem part_lrrrlllrrrrlrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlllrrrrlrlrll part_lrrrlllrrrrlrlrlr

theorem part_lrrrlllrrrrlrlrr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72eb18e3e3c363663697387639b0dc0796c78e361e4e5ce01ecb43b666c81d96763b60d8ee183bc38d98e73871e3c1d6c3b38378039d9680
  decide +kernel

theorem part_lrrrlllrrrrlrlr : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllrrrrlrlrl part_lrrrlllrrrrlrlrr

theorem part_lrrrlllrrrrlrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllrrrrlrll part_lrrrlllrrrrlrlr

theorem part_lrrrlllrrrrlrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72f84e71ec23ef23870366973b9238e5d31d0e5ca1b2d935c8d9b0e5d9c38792ed8d876701d93b2d93606b63a356ad1b60e976381bc8e3751c7207b3a9d0ec3747136680
  decide +kernel
