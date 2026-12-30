module

public import PeakReview.Proofs.MixZ28.Part0023

/-! Mixed root zero, proposed leaf ranks 26197466 through 26219928. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrrrllrrrrrrrrrlllrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f587b05ce273b36336439d6c66c83b363371876699b63039c7380f5a6cd8d9b0d9b1b3603cce6366c6cd8366d1b4da1b36366c03b399b1ccd981d69ccd86ce3698d9b1b3600ead9a366c6cd86b4da399b01d6b1b3366c35a6c6cd803acd6c61d9b1b361cce706cd8d9b0d9cc0766cc3cce6366c399b386cd80766c73361ccd8ce71ce1ce39c03b34d9a366c66cd8d9cc00ecd8d9b0d9b360d9b81d9b1b358707666cd86cd986e3683b35a366c36c0766c6cd86cd8d9b06ce703b4e35a6b4383b36366c366c6cd839b1b36075a6b46b6366c1b601d968ecd8d8e60f2d1d9b1b1cc0ed8cd1d673361b39c1b307699a3b366c36730d9800
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrlllrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7d961eac17389cf38e70cd90e766c66cc0f38e334766c66cc0e71ce03d96c9b8d8d9b0e71ce1ce39c03b4da366c36c6d1b360e5b1ad1ce8e70e673803ab5366c6cd86cd8d9b01da6d1b361b4d8d9b06cd8d9b0e71b1ce3600eccd9b0e66c738d86ba71b807666cd86cd8e71b0da71e38e7003b2cd9ce1879c738738dc1ce39c1ce8e70e71ce0e71ce01d966cd8c3b8d8d9b0e71ce0dc6c738e70738e70079c6c738d8738e70ce9d1d3a1ce39c03ccd8e71b0e71ce19d8ec3b1e0e71ce003ad35a35a6b983a1dcc475b1b361ad366c1b60ecd9b0c1d731b46b98da1c3d88f336366c399b87339c0db075b4da181e58f38d8c3b2d1d9b1b1b03b2c799a61dc668eb4da3670d800
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrlllrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrlllrrrl part_lrlrrrrllrrrrrrrrrlllrrrr

theorem part_lrlrrrrllrrrrrrrrrlllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrlllrrl part_lrlrrrrllrrrrrrrrrlllrrr

theorem part_lrlrrrrllrrrrrrrrrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrlllrl part_lrlrrrrllrrrrrrrrrlllrr

theorem part_lrlrrrrllrrrrrrrrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrrrrrrrllll part_lrlrrrrllrrrrrrrrrlllr

theorem part_lrlrrrrllrrrrrrrrrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrlrrrrllrrrrrrrrrlll part_lrlrrrrllrrrrrrrrrllr

theorem part_lrlrrrrllrrrrrrrrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f47a15d68eb43ad1d6830
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrlrrrrllrrrrrrrrrll part_lrlrrrrllrrrrrrrrrlr

theorem part_lrlrrrrllrrrrrrrrrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e718b4f4ec39d0e70d1d73823ac57746e1b18ed10d69d4d991ad3a9b320
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d69d66cb0ead960ec760ec786c1ad3ce2d39c5a1e7169d8ec2e41d8ec1d68ed0e700f5b0f0ec760f1c68ead3c56879d0763b0768ed0e700
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7ab51e9d07783878e3a3ad1e81dcda0ec3cd68d7278ce607780ecd69a1f5887c875a6ad9983ad7200
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d8eb05d89da9b583ad83b1d81da6b61d26b93c678e0d9e386d80eae7483acd3c67386c3c59b31d68f0ec760d9a07a6a6b98d66c03ab651ea1d6b43ad407e2c7ce160bb13b999a3763c33507599e33341d8ec0f8bb84eb47875b43b40ed1e1d6e343b41b3c703b17c709d9c9b4db183ae683b536b0769b501e5e8c3ae43b5b0d6c636cd86b636c079a768d80f51c756ad0ed401d731ae63a1ccee1c3c6770e1af47007b1678e31d69acd6c60eb9a0eb475a0f1e1cc1d8b3b1d863ad366c6369b3636607a6b4c74d69b01d5a3ab581d6b43ad43b1d803e33b1c3999b360f3b07875b0ee0763c33d1e878f001d9b19c9e3c3c783636c43ad8cd3c71ce19b620ead93659b34c1d5a6acd99800
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrrlrrl part_lrlrrrrllrrrrrrrrrrlrrr

theorem part_lrlrrrrllrrrrrrrrrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrrlrl part_lrlrrrrllrrrrrrrrrrlrr

theorem part_lrlrrrrllrrrrrrrrrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrlrrrrllrrrrrrrrrrll part_lrlrrrrllrrrrrrrrrrlr

theorem part_lrlrrrrllrrrrrrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7d1e85758eb0ea75830
  decide +kernel

theorem part_lrlrrrrllrrrrrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrrl part_lrlrrrrllrrrrrrrrrrr

theorem part_lrlrrrrllrrrrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrrl part_lrlrrrrllrrrrrrrrrr

theorem part_lrlrrrrllrrrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrrl part_lrlrrrrllrrrrrrrrr

theorem part_lrlrrrrllrrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrrl part_lrlrrrrllrrrrrrrr

theorem part_lrlrrrrllrrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrrl part_lrlrrrrllrrrrrrr

theorem part_lrlrrrrllrrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrrl part_lrlrrrrllrrrrrr

theorem part_lrlrrrrllrrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrlrrrrllrrrrl part_lrlrrrrllrrrrr

theorem part_lrlrrrrllrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrlrrrrllrrrl part_lrlrrrrllrrrr

theorem part_lrlrrrrllrr : start.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrlrrrrllrrl part_lrlrrrrllrrr

theorem part_lrlrrrrlrlll : start.l.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b54d8cd6b49ad96c91b61b355ad23836399c96c9b8e3670b99ce11cba4d721ab54d5b36236a872cdcc5a3698d696ce626b691ad063956cca6b46c9ad99b318d6ccd98c3a6d0db334c6d99a6b41d3681b4cd9c1b63b0d9b0cdb1e1b3618d9cc761b3639b066cd8ec366c6cd830f2c5e5cc27671c8cdb36366c183956cd8d9b09b4e3335a6b46d86cd861ad9c64d5b363920d9c6cd85b926cd8d9b0ce66d3611ad2d35a5b988738d8e71b0cda71ad8da139c6c738d86b46cd8db0d9b1b360d0d696b989ad2d9c6e361035cc0
  decide +kernel

theorem part_lrlrrrrlrllrlll : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce70
  decide +kernel

theorem part_lrlrrrrlrllrllrl : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce636730e71ce0d726b61ad35a0d9c6ce0d672d0e9c6e4d8738e9c1ccd399cc35a733606d1d236731acd987368d9b06cd6369ad60d9b1cd81b63636c6c1ad365b21ad8d72365b1acb660da6d1b63720e66cc6cd68d9b1ad073398e67630369c6d360db10e71ce1cec1ad35a366c1ad1cce9c366d835a6b46ce70386d2da4738e70e71ce0d69ad1b8dc0d9c6ce0d99b3618e9d1d3a1ce8e9d072e4e6730e7473a0733986b6620
  decide +kernel

theorem part_lrlrrrrlrllrllrr : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x74e8e9b90db46da0e9d1b4da1ce8e740e71ce0e99b9361b4dac1d38da6d0e674e070da5d236c6d986b635ac1b5a3a6d06cda359ab60e6d1b36c06d8d8db1b06b64d68d96b31b2d90d9cb46b4da5c836c9ae46cb66365b21b4da36cc6d90399ce06b365a36c4369b686da1b39c39c1b46cda8d9b0d9d386cd831b5a36b4366d36839d1ce8763b40d99b3836b46d721b359ad074e8e9d0dad1b5a06d06d8ba4d6cc5b620
  decide +kernel

theorem part_lrlrrrrlrllrllr : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrlrrrrlrllrllrl part_lrlrrrrlrllrllrr

theorem part_lrlrrrrlrllrll : start.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrlrrrrlrllrlll part_lrlrrrrlrllrllr

theorem part_lrlrrrrlrllrlr : start.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8dc6e0d9b1b0d99a35a6cc39c738738e706b4d68e71ce06ce36706cb4d96c839c7386e361b36361b363473636366c7381ce39b0e71ce0da7361b4e6c0d9b1b360d96a6ce3640e71b199b39c39c366c7360e1b363666cc61ce36334e71ce1d8ec1b4da366e0733983666cc6ccd98e80d9c73873346ce364d6cc1b4db0dc6e0d9b1b360d9b1b38365a6cb41ccd8d366c6c9b2d9839b1cd86e3706e370d9b81b63636c6c3671b8d806b96c8d9b1cd86cc6a6b35835b33661b36366c3663666359b300d6b1b1ad5a36c0
  decide +kernel

theorem part_lrlrrrrlrllrl : start.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrlrrrrlrllrll part_lrlrrrrlrllrlr

theorem part_lrlrrrrlrllrr : start.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3636c371b0cd69366c6d86d68db066d88d9b86cd86d36361b46b358738e70d9ce0d69ad1b360d68d9b310d995b370d9b09ad6c46e38cb66c7386d8d8635b36620dc7199b361b4d68db0e6d1b833691b3639b0e71b0e5c9ae435a6d1b3706cd8e6c1cce61ace5a06e8d9c696d235ad1b8d8d9335a40e6738366c6d86cd8db066d36369b426b1ce3a74366d839c73a1b39c0d8d9cc6b61b398d9b04e5c86e38d9b82e67384d9b1d86cd8e7066d398d6c6d08e59cb41b39c366c35a6b46d6833935b1b46b58da168d69b391b39c1ad35c8d69ad06d1b49cce636730d69ad1b3983390d9b86cc5ce366272d1b3639c3a6b46e0cd6c6d86ad68db063972070
  decide +kernel

theorem part_lrlrrrrlrllr : start.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrlrrrrlrllrl part_lrlrrrrlrllrr

theorem part_lrlrrrrlrll : start.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrlrrrrlrlll part_lrlrrrrlrllr

theorem part_lrlrrrrlrlrll : start.l.r.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d9b1c6cc6b62e435b63364d6c66c83b3636366c70d9b1c6c86b66d1b1b36386cd8d8d9b1c036c3acd1d9726cb9076666a3ad8e3698d9b1c6c81b0eb2765b26cb41e59a3b3638db18db19b206c7572b43ab65a6b03835b49ad6c474e86b59b3135acd988e9d0639c66ce36a6c17339c3a26cd8cd5b31ad46cb66356c836a6d46cda1b4e35a9b40d1ab5cc2da64d6b5368d6c9ad07538d9c35d3061ad9b1b360b9c67336704d6ad935a8d5b26b506b4da3635a9ad1ad4d681a3b38d9c16b689d6a6b46b535a0d5b4e35a6d0306ae96368dcc5a73366c2e91cada5a08
  decide +kernel

theorem part_lrlrrrrlrlrlr : start.l.r.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7671b30b6e44eb4da35a6c1b5a746b4d6818e5c9e53ae90c3a9799a27653ad35a35a60c6e4ec4356b46c6b935ad239d04d5733368b51ab59686e2d37336705b388e59da2d41cb5a9d04
  decide +kernel

theorem part_lrlrrrrlrlrl : start.l.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrlrrrrlrlrll part_lrlrrrrlrlrlr

theorem part_lrlrrrrlrlrrlll : start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lrlrrrrlrlrrllrl : start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9c2d366cd85d23a56d8b435b1b1b3635b05ada709ce36366c6ce0e93671ad8d68473366c2e9366c6cd85ad9c20
  decide +kernel

theorem part_lrlrrrrlrlrrllrr : start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad4d5ad0d5ad1ab5a0e99e4e86d4dad03635b1b386cd9a35b04d5cb46ae5a1ad35a3969b2d0793a3c9b90d5b2d1ab65c81b3707336635a9b0da69b4d1b539a830da9b46cd86d68d8d5ad1b5071b38d9b0e5b3826b4d68d69ad0d9b0d69ad1ab5a1ad3568d69ad03668d9ab51b36a1b536356b46ad6060e9c74e86ce9d072d397235a72e41b46cda68d9b0d69cb46b4d6831d368da6d0f274793c8397272e61cb9399c83671b360da6c6d36874e369b41cb93666cc3969cb906c1b36a39b0d9b1ce0cd6c6ce1b3635b04dad1b65b21b35a6cb41d3a3a743a9d681ae46d4dad0d9b50d9d3a1b36a0d80
  decide +kernel

theorem part_lrlrrrrlrlrrllr : start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrrrlrlrrllrl part_lrlrrrrlrlrrllrr

theorem part_lrlrrrrlrlrrll : start.l.r.l.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrlrlrrlll part_lrlrrrrlrlrrllr

theorem part_lrlrrrrlrlrrlrl : start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4e4da6d0
  decide +kernel

theorem part_lrlrrrrlrlrrlrrl : start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0da366c738d8723669b361ad86cd8e66c36c0d9b319b3366c26cd98e3666cd860e71b1ce361b361b3639c366c6ce0da4733639c6c366b0d9c7386cd8d9c1ace5a06cd3663366c73361a3666cc6b46cd8e66c35b00
  decide +kernel

theorem part_lrlrrrrlrlrrlrrr : start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3b23a790eb51d96c83a7474e874e8e9d03668f274764e86d68db2d074e8e9d0e9d1d3a06b43a791d3a1d6c8eb9074e8e743a7473a0733670793c8f2790db2e46d96c83a7474e874ec8e9e40e66ce03ad35a35a6b435a6b46d3681ac6b5a6b46ad686b4d68d5ad0361d969acd1ab4d686b4db0da6d0371b0d5ab4d5a8d69ad0d69ad46b4d681b36035a6b91ce39c1b361ac72e4e5c8e674e835a6b46b4d6835a1b9368e7473a0d66c3718e5c9cb91d3a3a741ad35a35a6b906cd8e6073a39c3933674e87386b4d68d9b068ec761ce1b31a74e8e9d0eb475a0d69ae46ce740d680
  decide +kernel

theorem part_lrlrrrrlrlrrlrr : start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrrrlrlrrlrrl part_lrlrrrrlrlrrlrrr

theorem part_lrlrrrrlrlrrlr : start.l.r.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrrrlrlrrlrl part_lrlrrrrlrlrrlrr

theorem part_lrlrrrrlrlrrl : start.l.r.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrlrrrrlrlrrll part_lrlrrrrlrlrrlr

theorem part_lrlrrrrlrlrrr : start.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b363b0d9b1b360cd9b1cd86b636c18e9d1d3a1d5ad06ce9d0d9ce81b1b3a74366d43674c6cd830ecd8d9b066b99b382756b46c6d68d834d6d4d8da9b060dad1b61b3866d68d8d9b09ad35a366c3746c335a6b46cd86b4d68dad061b3632d9b86cd84d9b1b87266cd8e70db1b4303671b3616e626cd8d9b0cd9c6cd846b58b9366b16b9886cd8d9b0e3671b6361366c738d86b61b38d8d9b1ce0d0d99b316b9c26ccd98cd9c6cd840da369c9b63685ae626cd8d9c366c6cd83369a6b4da11ad38b9366c731ccd9c16d3886d36366c2e67384d9b1b361ad35a35b066b6368d5ac6d08d99b3616b49b36370db1ce0cda69b4d841ae53a369673369c2e46adc9604
  decide +kernel

theorem part_lrlrrrrlrlrr : start.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrlrrrrlrlrrl part_lrlrrrrlrlrrr

theorem part_lrlrrrrlrlr : start.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrlrrrrlrlrl part_lrlrrrrlrlrr

theorem part_lrlrrrrlrl : start.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrlrrrrlrll part_lrlrrrrlrlr

theorem part_lrlrrrrlrrlll : start.l.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1fc70f30ec741f1c731b341ecb43d5075326d5ad9b360e66d9836b5a1aec0ed8787b0f406b8dc366c3c78738366c666cd8cd86cccd6c661b3363666c36666cce00daf1e0dce0f8f079c0d5d9c1d9b06bb360ecd81e8d4f4686b3536359ac6c356a71acd4e0da6e1b4dc1b4d8d7003d8ed9b039d60f1d1ce0e71ce1e3c39c1b33598d8d6c9b0da6d86cd80f38e70f1c6c1d98e8e9c399a35a9ad647386ad4d86cd9c39ce003763c3c7839c6c3c71e346b474e39c366c3c7878e01f1c731ad1cb71b8356e360f8dc1f1b007b1c6c6b4cf1e1ce1e3c39c03ccd8d63578f0e70f1e1ce000
  decide +kernel

theorem part_lrlrrrrlrrllr : start.l.r.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7d9ce1ce1ce307b8e398e6607a9d41ea3a88df61e878f078e3a0f6638791a33a5359ce36c366c399b361b6074e8e9d69839d1cea0e9d1d83671a366c738e1ccda606e66cd86cdb06b66c373603a76661ceccd076b0ed60738e706cd8e70d1ce36367873835ac6d1b35a35b006f19cc39c669a9ad360db63c3b1c1d3a39c364e663666cd872da7007ce1c730d6738e398d6c69b303e70ee0f38706b39c738733986cd8d9b0d9b1b3600f63346e6666b6339800
  decide +kernel

theorem part_lrlrrrrlrrll : start.l.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrlrrlll part_lrlrrrrlrrllr

theorem part_lrlrrrrlrrlrllll : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1e71b8738dc1b8e3c70374786f0f41ad1ae35b58371adb035a736b41b8d6d603a6b873706e35c39b803b8e39e0d686b62dc6b66c1d8d6b41d8d6d83c6b66c0736cc39d60e6e1cdc00f3c370f86f03c71cc1f0f0f870d9a369b4736b60d9b581b39b68736b01e36d0e6e0eda1dc01f1e1e386b436699ad6d83a6e839cdb30db6039b873a1cf0e7800
  decide +kernel

theorem part_lrlrrrrlrrlrlllrl : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e5cdb0e6d81ab6c6e079d873a0ee3700d69ce19cc9b3366cd8d6835ce360d9b1b3666b06b9c7380d6d98766c1adb30ecd80d66b46cccc6b36366661ab8d658d666cccc1ad68d6635b1acc35b1ab1acd6600f66d61ba0f3b3435d80e786e87c3e01b39c2d35b66c1b5a6c1ad6cd83ad3607a3b0f61d06cd68d99c366c6ccd9b0366c6ccc6ccd99ad80d6c6b706d366cd81b635c366cd9b000
  decide +kernel

theorem part_lrlrrrrlrrlrlllrr : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd335b36cc1d8db606ce6d9b06b6c07370e9d83a7873c03d86d6cd8d9b01e8ed69b01ec6cce71b06ccd6cd8d8074ed0de83c7b306f406ad4e65b330e5d2733a60d69ad1ad35a0d6cd86ccd8d46d66c366c6cd81ad9b0d6c68db361b36366c06d9b0d99a36cc6cd9b036cd86ccd1b6366cd800f4db360e9b660eb6c1d3b36039e1ce873b0dc074f38d837b03a7ad3606f38d80dd987a1bc3d036666ccc7334d9c6c1b58d9b360d9b1ad69ad01b2cd998d999b330db361b3366c1b36366cd806b66c356d9b0366cc6b4db30356a6cd8db34d81ad4d66d9b000
  decide +kernel

theorem part_lrlrrrrlrrlrlllr : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrlrrrrlrrlrlllrl part_lrlrrrrlrrlrlllrr

theorem part_lrlrrrrlrrlrlll : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrlrrrrlrrlrllll part_lrlrrrrlrrlrlllr

theorem part_lrlrrrrlrrlrllr : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d5334c
  decide +kernel

theorem part_lrlrrrrlrrlrll : start.l.r.l.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrrrlrrlrlll part_lrlrrrrlrrlrllr

theorem part_lrlrrrrlrrlrlr : start.l.r.l.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7771c78e1b341d9a61f1c746b0eb486ad0
  decide +kernel

theorem part_lrlrrrrlrrlrl : start.l.r.l.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrrrlrrlrll part_lrlrrrrlrrlrlr

theorem part_lrlrrrrlrrlrrlll : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4b9e1cf0770e781cd8dc39c7380f1db074ed078ed983c76c07368dd0e786f01ad35a366c35a6b46cd839ac78d61d363a6c035cf0e6e0e7873c0dc6e1b8dc07370dd9839e86f03c7878f035a7361ae35b681ad35a39b1cdc06e35c371ad83c6b878d6c00d5dc6e0ecd8371b8781b39c334dc6d986cec1b8e8ec1ad356a366b4369b51b3407b873c1dc706e370dc780e7b06f41dd987a07c38f1c1ba35a3366c6cdb0738e6c1cd8e6d60e6c737000
  decide +kernel

theorem part_lrlrrrrlrrlrrllrl : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b3ac758753ac1b31b3630f1d9878e878d3986d4d6a366d0dc6d61b3606e36b4366c6d6839b1b363703b1b5b06ccdb360736c359b603599b2b51aad5a86b4cd59cb0d666ad4037a38f1a35a39ac735b06d636b0738e74371b80753ac3a7434d9b18d9b1b3666ce06ccd9ccd606cd8dad8359b5a06ccd6cd8d835b660d99ad9b06b6b01acb3694d999ccd8cc355a9b2b594359ab1acd9986b35359b2c00
  decide +kernel

theorem part_lrlrrrrlrrlrrllrr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1dd9837b03bb360f6603e1c78e0da6d1ad19b636636c6b66c0e6c736c0da6c736cd073639b600ecc71d9b1b0e87663a3b36361d07665a3b36366c343b2d1d9b1b361b01ae98d74c374c6e981d35a35a6b4366c1b3636d0d99b60d9b1c6ce0d99b5b06b6b06ccdb0d6d80d95a9b32da51ab4d95a86ace5359b2c356a6ad94037a1d1f0e1b346d368e6d9b06ccdb3036736b439b5a03c6da1d3706db61b8074d3b36361cc369d9b1b0d983b1d9b1b1b078ecd8d8d980dac6d61cce60d69ad1b4da1b360d9b1b399ac1ae71ce06cd8dad0d733981adb30db360d6d986d9b01accd999359c6cccc355b29accd66435b1acc6b68d661acd58d71acc00
  decide +kernel

theorem part_lrlrrrrlrrlrrllr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrlrrrrlrrlrrllrl part_lrlrrrrlrrlrrllrr

theorem part_lrlrrrrlrrlrrll : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrlrrrrlrrlrrlll part_lrlrrrrlrrlrrllr

theorem part_lrlrrrrlrrlrrlr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7ed6c6c0f5a60f6cd83ad20f1c78e03e38f470d683fad307a1eb23c1ce3907ccd8c0eb499d30
  decide +kernel

theorem part_lrlrrrrlrrlrrl : start.l.r.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrlrrrrlrrlrrll part_lrlrrrrlrrlrrlr

theorem part_lrlrrrrlrrlrrr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ecd27b8770771b81ce370f1b8074f3c3743b86f0371e1e38076699e70f383ce1e603aaf8e39c399b006f38e63583ad30ecd31d40
  decide +kernel

theorem part_lrlrrrrlrrlrr : start.l.r.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrrrlrrlrrl part_lrlrrrrlrrlrrr

theorem part_lrlrrrrlrrlr : start.l.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrlrrrrlrrlrl part_lrlrrrrlrrlrr

theorem part_lrlrrrrlrrl : start.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrlrrrrlrrll part_lrlrrrrlrrlr

theorem part_lrlrrrrlrrrlllllll : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x78f42e7139c6e1a36d36875b41b66c3ce06cd8e63786f0738355ab51ad472d2d95b28d56ad403b6a6d43b3683b361e701e3c2ce71ce18d786d9b073c1bad836cd83c6b41b2b94d996d323569ab94355b29acb5a646ae5356ca00
  decide +kernel

theorem part_lrlrrrrlrrrllllllr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad3b363351d9b19b21d9668ecccd0738e7074e8e74360db361d86ad4d5b21ad335a6b641d634da6d60d66d3681b398e6b60d9ac74d73035b1c6d370399b1ad8d99b3606b34d99b336681b34e6b60d66b5b00d9b19d266cd8cb99ce146cb4b695d286cd8cd693366c6673398c8d65c99b2b6694036d9b0d39b331cd99c0d666d58dab035736c39d81ae71b80765a3b2d0ead1d6839c4e747386366c6cd86cd8d9b1b3606b3636c71b63a06cd6369ad835a738e701b34d63666cd8d9b035d8e8e9c0d666b666cd06e71ce01b36333671b3864d9b1b19b36366c3235a65ad8a6cd32d9b190d9b19c738e6331b3338d9b1b1986cccd9a64d6666cd8cc00
  decide +kernel

theorem part_lrlrrrrlrrrllllll : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrlrrrrlrrrlllllll part_lrlrrrrlrrrllllllr

theorem part_lrlrrrrlrrrlllllrl : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d8ed35c839c3b61d72e41cf039d1b8738dc1d3a8dd0e9d91ce80db51e1ad5ad0ed06cce71b0e5ad4e03ce29acd5b26ad690db4db20d6b64d6cd21da6d40759b4cd983acd9b1b1b3603c7ac0f66687b38e6078f40eac76479998f38e70c1d3a3b1da41da8eb560ed1da80e66c7336d0e706ad4ea3569ccb946ad5a00
  decide +kernel

theorem part_lrlrrrrlrrrlllllrrll : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x76669b3639c39c6c0ed368d9b0d9b1ce0d9b1b361b36366c03ad9b1cc6cd81d9b1b361b363986cd8d9b0d9b1b3600f66c6ce0d9b1b361b3639c6c07b36366c1b36366c366c738d803ab64e71ce1ce361ce39c366c07b2738e639c6c39c7386cd807666cc6cd8e70d983b3364d9b1ce1b3600ecd8d8c7671b3861d9b1b1b0ecd8d9b0d81d9c663ccd88ecd8d34766c6cd86074f38cc3a766c660e9d99874ece3300d6c786d35b07339d06b3663a6b98366c73367035b1b86d367301ad8cb94db1b16d8c8e55ccb50d9b196b98c9b36362d9b38646d32e535a65ad8c80
  decide +kernel

theorem part_lrlrrrrlrrrlllllrrlr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e71ce13738e706d9b06b4d8b5a6b44d9b16b4d6886da35a366c5ad49b362d66b106e673836cd836666b4d68c6acd69ad18399a6b1ab59a4d5acd880
  decide +kernel

theorem part_lrlrrrrlrrrlllllrrl : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrlrrrrlrrrlllllrrll part_lrlrrrrlrrrlllllrrlr

theorem part_lrlrrrrlrrrlllllrrr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1f2c3d9982e713b51dab074ea1ce39c0eccd98e71b8738e7035a6c6e361b38dc6c07666cc738e70e71ce06b4d8e71b0e71b8738e70075cb91b2d98da0eb671b30d9b1b361ccd9c01d969b331ce3639c6e0dc6c6e3700eb4d9b18e71ce1ce39c1ce39c39c73803b33663966b60766c6ce1b33366c6cd801d6968ece39c335b10f2c799a5c83ae4756cd21d68eb64036d1d86cb4d696c873356cb41b66c3b4365b26b4b5a439ac6b4d96c81b363635b1c6b63873398355cad1ad46d2cb5b1974a355cad00
  decide +kernel

theorem part_lrlrrrrlrrrlllllrr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrlrrrrlrrrlllllrrl part_lrlrrrrlrrrlllllrrr

theorem part_lrlrrrrlrrrlllllr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrlrrrrlrrrlllllrl part_lrlrrrrlrrrlllllrr

theorem part_lrlrrrrlrrrlllll : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrlrrrrlrrrllllll part_lrlrrrrlrrrlllllr

theorem part_lrlrrrrlrrrllllr : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f666cc1ead41e27b3350f508afa8a94
  decide +kernel

theorem part_lrlrrrrlrrrllll : start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrlrrrrlrrrlllll part_lrlrrrrlrrrllllr
