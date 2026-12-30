module

public import PeakReview.Proofs.MixM1.Part0028

/-! Mixed root 1, leaves 569269 through 589230 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrllll : start.l.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce39c39c7382da69a6d5b24dd23584e71b1ce3985ab5a62369d28e71ce1b8f05b99b136cb99a2369a36a6dc6c7311b4dc82738e70e71ce0b7526b1ac6d973344dad48d9a846d5ad24e5a5d482d6ac95a99ad2d3a534d65ad26b62d1ac2d6ac9356d2b4c5a351365ccd1752752c6b1ce3639c730b596cb4d4d136673345d48ea59a16aea56988
  decide +kernel

theorem part_llrlrlrrrlllrlll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrlrrrlllrllrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d9b360b66c6cd86cd8d9b04d9cc6cd9c16ccd6366c6cd08d9b1ac6cd8d9b05accd9a6b09b33666b0b5a90e66cd86cd9b06c6cd8d9b0dce1b1e364da0c6cd9b0d9b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b726c6cd1cb71363659b04d9b1b346cd8d9b05b33366c6b082d9a6a6d3636685ad4a6ad662c6d2cd1cb64d8d966c3666cd6c272dc47362cd960b5a6a69b3a742f13c58d585366c6b1b3636685ab56628d9ae54d174a752b04da6cd85ab6689b62e91b52cd1b398d9ce0b669ac6cd8d9a135a6b616ad99a23669b38d616ad6626b58b905d2cd33566cd316a74ac6a2356b31749d29ac6cd358d9b1b342d6b1356cd3168d696685ab56989acba9669a2e90
  decide +kernel

theorem part_llrlrlrrrlllrllrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd68b5a93658e9668d9b1b3985b334d9b1ac26d35b0b56cc46ccd99a2ea4ea582d666b598b394d61359a6e2e4d63585ad48d5ab3169d28
  decide +kernel

theorem part_llrlrlrrrlllrllr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlllrllrl part_llrlrlrrrlllrllrr

theorem part_llrlrlrrrlllrll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlllrlll part_llrlrlrrrlllrllr

theorem part_llrlrlrrrlllrlr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x76339c3b19ce0b69b1b713721b4da36b4d9b09b6c41367361b39b05b363668d9b1b93608e71ce1ce39c172cd34d5ad926cb474b342733639b1cc2d5acd10ec673876339c16cda36ce639ce09b5b1b3984366d1b73879c136ce70d9ce0826ce70d9ce0b69b1b6d13721b4d8dad8d7309b9d104738e70e71ce0b7334e71ad09ccb56cc46e2ea4e961b9c6cd8738d9b04d96ccd639b1b342365accd9a6b09cce70b6a4139b1ce1cd8e705b2e4d8d639c5ab99a272e91b52cd082
  decide +kernel

theorem part_llrlrlrrrlllrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlllrll part_llrlrlrrrlllrlr

theorem part_llrlrlrrrlllrrll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrlrrrlllrrlrll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e36366d0dc6c2da6d1a734d1366c6cd87336369b05b363535a6b1b22366c69b345acd626cd3366c6a2ea50f1b16b473338c6e39c399b439c73438e69ad1c9ada3911b332d9b1366d1a6d345ad282d66b17326ad64ad1aad46cd8b54da66cc56b4e23569ab4136c9b46cd1b36c8d9b05b34cd9b1a26cd34dc9b1ac2d6c46b58b4e947336a366c39c731b4da0b5a6c6c9ad35a399136e26e46cd86d936e2366c16ccd99a88d969ccb645ad929b3562d05d2b3534d5b34d1b174a752b1ab08
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrlll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrllrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ae99d8e83719e83671ae61b398e9ce0c371c66ccd98c6e39b433a583e3b0e781eacd6072e71da3a0e6c787aa07b0d639c78786ccd98c0cd99cc66b4b46b63b4366c760ba96874cd59b2c1af0d8d9e1b319ad2d0d9b5a46cd58136c66b6366c26cb9b446d35b0b8dc586d8f0ec399ce1b6366c18e6c66b636730c36731d367066d4b646cdc2da066d38d8d72a356cc5b26b64b6474b4d61b365a7282359ac6cd86cd9a1acd8d66b0d9d1b3605ad3534d69cb1ab50b1ccd8d8e59ac7386cd60b56b353160
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrllrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b339b44e5b88db459b2c39c6b61b3639cc31b8cda6b611ad8dcc2e71b38e139b1702d9b3a166c6d4738f0d9b1c2e968e6366cad04dc9b1cb3472db135b23659cb05d3366c688d9b1a6ce398d6a16b564a6cda98b0
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrllr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlllrrlrlrllrl part_llrlrlrrrlllrrlrlrllrr

theorem part_llrlrlrrrlllrrlrlrll : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrrrlllrrlrlrlll part_llrlrlrrrlllrrlrlrllr

theorem part_llrlrlrrrlllrrlrlrlr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e39c39ce0d5acc3786c7364da1e3b83760ec6b1e3641d0e67361ce39b0746cd8d9b0dc6c6e4d82366c6cd86ec370f19b05b7136c8d9672c39b4db09b6d11d3c2cdc5826cd8d9b0d9b1b360b69b1ac6b64dc8e59b043ce1e781b363366c68770ed366c0ec79b03b358766c1dc39983cc76731d39c0770eb6367301d9cc7639c0ecd83b3987a0359acc1bc39c3c738359b30e761b7078dc639c8763cd60f1dc0ed8733c1d8dc606b41f360dd83b871e30f6707b3581d8e3ce1c0d6a39e38c735b1ce611b2d39e161d9b0e39b8f0c39a7333418de1b1b361bb83783b1c73071ab9b44e5b236c59b2c39b3639ce09b2d9ad846cf30b4e6c5c082
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlrrrlllrrlrlrll part_llrlrlrrrlllrrlrlrlr

theorem part_llrlrlrrrlllrrlrlrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x799c3c3b4cd6c61f039c7383b33987741cec0ea4e71cd86cd8d9b07639c399b36063b3a61b331b368d6c6e18733399cc4d9b85b38e71c21e71b3630f60d7339c1b8ce0e71b33399cc419cce62d6369c6b6385c3671cc39b1b3398cd61b36359ac08e69b61ad35a1d8db0d9ad05b3636a39b1b4273362d8d9b170d9ac39b1cce62d87336682d6a6733668d610f1ce19ab3366cb46b0d5b30738d8f0ea4766730f43ce39c1ead40e71e3583b33661dd07639e035ab263c6c6b8d86cd8d9b0738f46c366cd81873363c3366c4e6c6b361b361ce36c366c19b6366c366a366c6cd082
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72d9672c6cd1b4d96359b03798f360799cd83cce1d9b01f30f31d9cc06b335a6c6a0f387706cd34d966c6cd0763cda0f1d83b6875b0763d03a75b1b81d8f35b01d6c6e0ecd83cd875b00d6b03d7306eb1da07a3d606b561d9c38eb61c399cc3b3871ce0c7b83e0e9c78c3e707b606e3b1c0da3d1cc9b69b11b66c4e7161d9b0e39ccc39a9ab410ee664d5a35a6b4366d1ad35a06b5a6b47326b4d5a8d9b10733659ac6cd8732d396369b03d1dc70ece701f18ecd83b8e70766c06ee30ee31d9b01b3534e66d1b206b996a6ce2e43c7385ab5988f98f381cecd8707cc3706acd968766c38ecd870e71cd43b361c7383a40e8
  decide +kernel

theorem part_llrlrlrrrlllrrlrlrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrrlllrrlrlrrl part_llrlrlrrrlllrrlrlrrr

theorem part_llrlrlrrrlllrrlrlr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrrlllrrlrlrl part_llrlrlrrrlllrrlrlrr

theorem part_llrlrlrrrlllrrlrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlllrrlrll part_llrlrlrrrlllrrlrlr

theorem part_llrlrlrrrlllrrlrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36358d9b1b342d65d2cd313599b34d175235a95a8d9b1b361b36366c16cb3634da6b2c6c89b3635a366c6cd82d666cd311b34cd9b1a2d6a4d5ac9682e9596b562d35344da9669a6b34d9b1ac2d6c935ac968e9585ad648
  decide +kernel

theorem part_llrlrlrrrlllrrlrrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3670d9cd82d9b1b346cd8d9b04d6c6ce616cd3669ac23666b1b3636685ab59a26ad9a2e90d9cd86ce7071b36366c366c6cd826cd9c366cd82d9b1b346cd8d9b046cd8d9b0d9b1b360b66c6b1b936359a1366c6b1b3636685acb669a20b599b34d616d49ad4b1cad1b4d8d9a35b26e46cb3582d666cd3135a69b363585ad2356cd31674b04
  decide +kernel

theorem part_llrlrlrrrlllrrlrrrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad9372365b49ac359ce272d91b8b59b1365b620b6c59ca6b1ace62cd6c58d9a1366c6b46e4d8e5c9b05acb966988e59a66b62cd96316b49ab598b43ad86b1b38da6c46cb67139c5b336621d99b4c3c3ae61ccc399cccd9b1066cf0b6367316399b0e6c733c2d86cd8d9c09cb7136c8d96b589cb0d9d1b4dc26cb9b446d362d99ccc4dc5b3620b66b166d2c6c6ce399c2e3673858d6a846ce2e366c58d9a36c6cd8b86b4d82d666cd6344da59a66cd98b8d8d85d282
  decide +kernel

theorem part_llrlrlrrrlllrrlrrrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x79c3ce0da8d9b1b361bc36399b04d9ce1ce705b36366c366c6cd8239c6cd8738d9b05b936359a36c9b646ada4e5c826cd8d9b0d9b1b360b669a6d36366843b8786b34d66c6b073b83783b1e878c379c1e3b81e70ecd83b87680d68739c3ce0d6b2371b1b4d873b0de0f1c6e41c1ec3c366c3e61ec1bd0d83a39b26dc46d64d96b621d6c38f46c8d9b66c4139b1b361f0d8d9b05b64dc8e59b0dce26d91b2d6c4d96082
  decide +kernel

theorem part_llrlrlrrrlllrrlrrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrrlllrrlrrrrl part_llrlrlrrrlllrrlrrrrr

theorem part_llrlrlrrrlllrrlrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlrrrlllrrlrrrl part_llrlrlrrrlllrrlrrrr

theorem part_llrlrlrrrlllrrlrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlllrrlrrl part_llrlrlrrrlllrrlrrr

theorem part_llrlrlrrrlllrrlr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrrlllrrlrl part_llrlrlrrrlllrrlrr

theorem part_llrlrlrrrlllrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlllrrll part_llrlrlrrrlllrrlr

theorem part_llrlrlrrrlllrrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrlrrrlllrrrrl : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e3c368f8d8e781d9b1b31b36366c0799b1ccd83b334d99b01e71ce1ce39c0ecd8d6366c6cd03ccd8e71cc1d65b34d01dc70ecd8d9b0d9b1b3603ccd8dc7307666c6cd8d980ee370dc6e0769b1b361b4da369b01e71cc738e703b36366366c6cd801b439ce1ce705d66b43ab5a0f1e0ead61e38ea1bce1dc10eb4d9a1d69b341da3b41d9a6cd0d9b336683d1dc3c36808e71ce1b8dc1765ccd0e6750f51cdc39b08dce389b9c7386e39c10ee36371b075a66cd8d607666cd0dc71ad9075b2358e6e370dc209ce39c39c7382dce39c39c73826e71cd1ce39c11b9c6c738e6136cb9a6887a371ce1b8e7070dce39c39c73823738e70e71ce09b9b1b1ce39b0410
  decide +kernel

theorem part_llrlrlrrrlllrrrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1dc3b833ccd39c6c1d6b21d5b30f41d6c8d639e38879c731b8e703ad34d9b1ac0ecd399b0756b303ccd39c730756b30756cc367404de707386f30e705ea3363798ee09b69b610ead61ea1ce1e8ee1e137398dce08239c738738e705b9b873613738d8e71ce08db34dc6c26d5b243d1b8dc26dc7386e37046dc6c736137334e71b082738e70e71ce0b6cce66c26d6a46e4e51b9c731ce39c137334e71b08dab6626cba410
  decide +kernel

theorem part_llrlrlrrrlllrrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlrrrlllrrrrl part_llrlrlrrrlllrrrrr

theorem part_llrlrlrrrlllrrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrlrrrlllrrrl part_llrlrlrrrlllrrrr

theorem part_llrlrlrrrlllrr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlllrrl part_llrlrlrrrlllrrr

theorem part_llrlrlrrrlllr : start.l.l.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlllrl part_llrlrlrrrlllrr

theorem part_llrlrlrrrlll : start.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrrllll part_llrlrlrrrlllr

theorem part_llrlrlrrrllrl : start.l.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab662ce94d6399a738d85ab5926cb99a2d1ab42d6a93599d4b34d168
  decide +kernel

theorem part_llrlrlrrrllrrl : start.l.l.r.l.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae6367382d669b34d6135a6b616b52356cc5a6a3673878ce705b363668d9b1b93609b366367360b59a6cd35847334e71cc2d5acc4d5b345d20b6a569a6b34d9669ac2da935a94d584
  decide +kernel

theorem part_llrlrlrrrllrrrl : start.l.l.r.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8ba4e58d6369b616ad9a26d8ba46b52cd0b572b4c4d6672cd345d23a95a35cc6ce705b3358d9b1b3426d8d6c2d96ccd11b34d9b1ac2d6a4d5b3161ce70e7382d9b1b361b36366c135cc6ce705b36358d9b1b342366c6cd1cd8d9b05ad34d9b1ac26ccd366c6b0b56b3105ab5a68b93a5358d9a6b1b4d8d9a16ae56626b2d9a68ba46b54b3426da2ea4d96395a35b1ae616ccd99ac27368b6a46ad98b93a582d65d4b34d11d2b4cd5ad345d27529a8ba935ac942
  decide +kernel

theorem part_llrlrlrrrllrrrr : start.l.l.r.l.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8e70dd1ce0b66c6d9361b36373a26d904d9ce1cce705b3635a366c6d3608e71cc738e705ad34dd26c6b09ccd39c6c2d5ac90e738739c178cd8de3c26e7443ad91c7a31b993763c209d8e39c3b1d87382d9b1b64da1b368db4db09b6411ce39c39c7382dab6689ba91b346dc6c6e36136cb99a236d49b04e71cc738e705b34d36d49b1ab082
  decide +kernel

theorem part_llrlrlrrrllrrr : start.l.l.r.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlrrrllrrrl part_llrlrlrrrllrrrr

theorem part_llrlrlrrrllrr : start.l.l.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlrrrllrrl part_llrlrlrrrllrrr

theorem part_llrlrlrrrllr : start.l.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrrrllrl part_llrlrlrrrllrr

theorem part_llrlrlrrrll : start.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlll part_llrlrlrrrllr

theorem part_llrlrlrrrlrllllllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x79c738738e7039e1e361ce3c706b365a0f38d8e71cc1e3c366c3c786cd83a90f1e1ad86cb64dc5c8c739c39ce0e8d9733450ee39c371ce06e39c39cf0365b2738b99079c738738e703c786cda1cf0e6c1b2e6688738d9b0dc5c9b4e46b648db86dc1ad61ce3639c6c2c0d596b62d3a53439c5b272e4e711d26b3534d71ac6ac2c6ccdc99b0b56ac93a785c86b64ae94d6c572872e4e7137272365b4cd139c6b86b351ccd9c366b058ea6d691b1cdb388e705ace34d71d1ab09ce38d90d9725ab5926ad98ba474e2e4d7141d0
  decide +kernel

theorem part_llrlrlrrrlrlllllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7c70e5b39364e69c83ce70e6e078e783760d69a9cb4d903b36366c1cce639691ad9b1b360da726d347520e9d9a73076e1e0f19cb939c4dc9c81db1b0e5b23b36366c1b36365c90359cb16a6b4b1ac72cd62d5a53566cb17528d695a836671b34d36626cd8cd68c734e4e71367272356b31399ae1ab51ccd9ac161cce2d35696399725ad649b07994eb18d99c6cd8d369c273363c35b23c0db26ac72ce366c4e606ad590
  decide +kernel

theorem part_llrlrlrrrlrlllllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrllllllll part_llrlrlrrrlrlllllllr

theorem part_llrlrlrrrlrllllllrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad4ad4d34d99b5a4e3616b526ba29ad92b946b0
  decide +kernel

theorem part_llrlrlrrrlrllllllrllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x771e70e1ce718e686ecd83a70e6b1ce7180f91e70e1f06d3b863c9e8c399b360e6c6d3ce1e06cda3a66c03ce1e1dc3998f1ce30e71b8ce0f3871dc39c61cd8d6701b8f31c39b1cd8379c61e70e39b0366cd86b587933b519b0d9b3403c6e39c1cdc1b4b6366396d31b38c1cce6369b0dcc3599b4e5a361acb69a81e370e69cd0f1e1ce39a0d6cd1b51b366c366d0369b5a46cd86d3366c1b6c8d9b0da6d691b3606b64ea80
  decide +kernel

theorem part_llrlrlrrrlrllllllrllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x770f0ec71cdc61ccdc1e638ec6b0e6c7380dd9c1b87670d639b06f336703cc71ce581b3668d6b0e9e31b61b36680e7a3d81e7cc06d9368e59d0f1ce31b646b38e581e70e3b8738c39ac733383a71e70d61cd8e72c0d5b31aad69a03c7873639a1f23c371cd81ad68d8d9b46b06cd3726c3a66cd8399b5361b36c8d6c0d6a7506e3a70e6730dc6e1cd39a0d6c9b437499a6d9b1368d86cd358da6cd060
  decide +kernel

theorem part_llrlrlrrrlrllllllrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrllllllrllrl part_llrlrlrrrlrllllllrllrr

theorem part_llrlrlrrrlrllllllrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrllllllrlll part_llrlrlrrrlrllllllrllr

theorem part_llrlrlrrrlrllllllrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f9c3ce03e71ce1b8e700f3872dc6c6cd878dc399cc07b87703b87c1b36366366d1b3600fba0f81f3c70dcf006f8f0e69cc3c786e39a03e3c1e38dc6c73361b8dc39a730039c738738e705b34d8dc9b1b09b3639c6cc2d56cd311ad34d9b1b0b535aa586e39c371e38356cc39b89b646cc73998e6e23668639c7361ce39b071b36336c9b1b08d9b1b1cd8d616ad98a6cd3366c62e940
  decide +kernel

theorem part_llrlrlrrrlrllllllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrllllllrll part_llrlrlrrrlrllllllrlr

theorem part_llrlrlrrrlrllllllrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1f9c1d73839c1e9c0f339a39b0e660eecd83a70e7331cd9c60f6706e1e70e39ce301f23c9c3e0e666c74f186cd9b07363999ac39d1b3600d7339a3939a721ccdb1b1b31e307a3c6e0ee0d669a6c9cd393990e67346d31cce46cb69a9a356d403ece0f271ce0f479381e670f38d8d9b0e673407999c3ca35cd3936c4e69b21cce366d1b1b3875a3a00d6d1ac6cb63645ab2d66a68b1b5335b346d0ba946b52b34734d9369399b27234d9ac6b1b6366858d9b361b361b339b0e67066acb59a9a2c36666cc57529ad92b940
  decide +kernel

theorem part_llrlrlrrrlrllllllrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e4fc3837c78dc1cf01be3c371cc3c786e37003c9bcf0cf86e1e37003ce1dc1accd9a61d8e3b18e66c371d8e1cd398346e39c39ce0d6a39b26e46cd61d8e39b88d9b04738e70e71ce0b569cb4d9139b1b31cd8d985b35887638d9b1a6cd8d90dc74e1ce39a1b8e7341ab9988dcf079c1b336661e70e3b1b30e69b0ec71e70e1cd39a0e90e71ce1ce706b51cb93993727231ce39a39e1cd83a365a9ccb6440
  decide +kernel

theorem part_llrlrlrrrlrllllllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrllllllrrl part_llrlrlrrrlrllllllrrr

theorem part_llrlrlrrrlrllllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_llrlrlrrrlrllllllrl part_llrlrlrrrlrllllllrr

theorem part_llrlrlrrrlrllllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlllllll part_llrlrlrrrlrllllllr

theorem part_llrlrlrrrlrlllllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e7387370371cf06e39c1b335983ccd8e71cc1ce39b0e71e360d5b3035b2d98734d399a31e3c3a8d666b4d10edc370739c3c3669a9b4d3641dc7386e39c0e71e3c1b8e781b3359a0766c6cd8399a7331d239c6cb6686b4e4d69c8c0d65ad2b4c39a69b2734e68e6469ab5335a6a68b1ad34d69b2335ab2586ad92b35686ce68ec4e6c72356c9369ac6b473366a163969b2734e4e64749ab53359ac6ac2c39a69b63615ad4b1ab64ad9418ecb668738d9a3c71b360e1cba8d99a736358473639cc2d6c4d99ccd168799b1ce3983c786cd873c366c1ad83b2e6687363668f1c6cd830db86dc1d1ab365a89b8d8dc730ba941d4733662cd68d4d99a6cb6466ad592e46b52b5a51acd508
  decide +kernel

theorem part_llrlrlrrrlrlllllrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e3c70e7a3c0d9a6b1b3636683c738c6d91b338d961d8d63c738c39c738ce06b60e71b361ce39b06ad6686e4d8e98db89b46cb3a0c366e46cd86e36399b06d1b58cd6cd1b426cd8d63726c6ce0ba744373d81e706e4d8d66c39b31b646e39607938ee1ccc39b1ce0dc798e1cd8e6c0ea66d68e81ce3e1b0f1ec3e03669ac6cd8d983c738c6dc4738ce3a1dc39c63b1b38c39671ce3381d381b8dc399cc3c6e1cd8e60e66d4c366cd86b5874cd9b0d9b3418da9b91b3586e36c8e66c19b2d98d56b4d08356b30
  decide +kernel

theorem part_llrlrlrrrlrlllllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7cce639c7380dd9b1b3980f63b079c3b8359a6cd3581da6d839ce1b9c1ad40fc738739c06f3398e71ce01f1e0f1e1b363668d9b1b3603b63ce079c3ce0d669b34d600d6b45d2729ac6cd8e6730b56b344d6cd1748d6a59a0
  decide +kernel

theorem part_llrlrlrrrlrlllllrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrlllllrrll part_llrlrlrrrlrlllllrrlr
