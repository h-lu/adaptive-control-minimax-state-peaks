module

public import PeakReview.Proofs.MixZ16.Part0001

/-! Mixed root zero, proposed leaf ranks 14709589 through 14731563. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrrlrllrrrrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d6cd0bad984ea69ce91b5356ad0db505b4dc6b08eb17275366b46c6d5a35cb40ce753639d410d96cd1b35a3635a6cb91b4da066b6635a9b1b3968da6d031b363969b8b91ad35a0e969ab64ea35a60cd9b1ad35a356b41ab36365c9ab91ad35a061d35b30b6b6613569b3351cdad0e96c19ad98d71ad3a360836b456cd9b0e89b632b651cd3c39339b14d59b1cda86cc6b1cd8f0e4c1ad33a6356c9ab51ad3a0d6b4370d69ad1ab1b2e4d5b235a6b41d2d3699d306c36b456b4d5a99d23a30d66cce1d19b38d9ad1b0d74b431ccadad1603d0
  decide +kernel

theorem part_lllllrrrrlrllrrrrlrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1add470
  decide +kernel

theorem part_lllllrrrrlrllrrrrlrlrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x736a38d33c65366b4c7361b31ac6cd5a8f0e4d0d9d1b1b35ad06ce1ac6d4d8db50da631b363a674c366c35c6c35a66c6cd69ad06ce1b340dac59ad35a99d30e8c6ab9478cb36a58e6c71a6a6d8cb40
  decide +kernel

theorem part_lllllrrrrlrllrrrrlrlrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b58d6b46c736b40cd9cd8d704d9ad1c72e4e719cd23672e41b2d9396c8d726b4355cad46cb5365b206e61ae5c8d8d5b2d1ae5c835a6cb51cb4d686d4d5b2d030eb64675ac2764d99cb9396c8d9d03b60ec9b33635a6cb646cd681d03669ad361cb6369d46b419b335a6c3674731ad365b88da6e40c6ad36696a3969cd8ce690e57299d355a839b551c38da9ab65a1b8b64e5728d69d078ea5a187535b1b0ce9b4d984f1789b1ad39a66c8f19e21ab53999b239726cb64366ad56a81b9872e4d8d9ab472e436ad1ad365b21b6a0c0
  decide +kernel

theorem part_lllllrrrrlrllrrrrlrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrrlrllrrrrlrlrrl part_lllllrrrrlrllrrrrlrlrrr

theorem part_lllllrrrrlrllrrrrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrrlrllrrrrlrlrl part_lllllrrrrlrllrrrrlrlrr

theorem part_lllllrrrrlrllrrrrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrrlrllrrrrlrll part_lllllrrrrlrllrrrrlrlr

theorem part_lllllrrrrlrllrrrrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x768bd1363b33661c75b2386c369b98732b5c97486cb72c365b50739b435b26d1ad3839acda1b8ce71c3a399b4e1b40d9d1b39b01ad9b03c9c69d6938e706da635ac5ada630db4c6b4b671ad361835ad1ad6d20e6b3686cce718da35a71b4d86d81b59b4366738c746cd8dc35b1b0db01cda6d0e6b663680e66d8d80
  decide +kernel

theorem part_lllllrrrrlrllrrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrlrllrrrrlrl part_lllllrrrrlrllrrrrlrr

theorem part_lllllrrrrlrllrrrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_lllllrrrrlrllrrrrll part_lllllrrrrlrllrrrrlr

theorem part_lllllrrrrlrllrrrrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x79c5d3a26d0f38ba744e0db272f18e5e235a3ad1c6d6c3874db0e3a6b61b06b93c5e301d7306d93c678c78ced1872e46e5b0e36cb618e9b361b1b4d9b0d83972768ced1c03b3980
  decide +kernel

theorem part_lllllrrrrlrllrrrrrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b93d17a2363ad98675acc2793674cd0f0ec9acd69d1b0706f470dec8c0d6b86cd986c6b66c366c361ad8d9b0e35b1b361b06d6c38dad870e6d19d36c306cd8d5ad1d30da6c358d9b1b361b63863666b4da361b4d87386cd35a6b46c371b0d9835b31b361cc72d98d9ac361b358d9b0d8d9b31b361cc039cce6c0e5a7a2ed11b1d70b93a9b36356b47306739b1ce08dec8c6ed9181ad9b0d9b0e35b46ce1366b1b361b1b358d9b0e0db361c7366c31b4d6c38db1b361c0e6c6e1c99ccd26cd8d9b0d9c3639b1b87261cb66366d0e35b1b384d9b346cd8731acd9b0d9b0e01b9c0
  decide +kernel

theorem part_lllllrrrrlrllrrrrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2d9a36d26d91cb66cc6c396ce68c1dcc36e606d4d8d5b173638c6b8bc50e9b5ac7074dab6301cd383a9d335b389b50f2790da6d1b2d4e5d21d36b239b50360
  decide +kernel

theorem part_lllllrrrrlrllrrrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrlrllrrrrrrl part_lllllrrrrlrllrrrrrrr

theorem part_lllllrrrrlrllrrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrrlrllrrrrrl part_lllllrrrrlrllrrrrrr

theorem part_lllllrrrrlrllrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllllrrrrlrllrrrrl part_lllllrrrrlrllrrrrr

theorem part_lllllrrrrlrllrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lllllrrrrlrllrrrl part_lllllrrrrlrllrrrr

theorem part_lllllrrrrlrllrr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrrlrllrrl part_lllllrrrrlrllrrr

theorem part_lllllrrrrlrllr : start.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrrlrllrl part_lllllrrrrlrllrr

theorem part_lllllrrrrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrrlrlll part_lllllrrrrlrllr

theorem part_lllllrrrrlrlrlllll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce9b438da6c6ad58d5ab06e7035b4d871b2d5ac6b50db036c78a6c6d8da35ccd1ab71720da6b561ce8635d3a873886d36c39730b9c6c4d69cb46b356a1acd6c5c8da359cb46d066d368da96d4c20
  decide +kernel

theorem part_lllllrrrrlrlrllllrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b66c36c6d8366d839b1b61b38d836b474e1d36c1b636c39c0db346d8f06cd86b4d8db0d69b474e06d8e639c39b46e036cc71b66386d9b0e35b361d06ce3670f471ae8e81ad3a674c399cc733a606cd6366b8371b81ad938d698ec66cd86b61e3366c3b0365a6b4d35b10d99cc738d8ec35b30e71c746b41ad8d8d6c69ad61acb5a035a6c6b664d6a1ad358d6cc9ad41b3a70d9d3806d4e3598d6cd8746cb66c3a0d9d1ae1aba3c8d99d1b903669d33a61b363c99b4c0d9b1b39c1cd8d9b03599a9ccd98e35a61ad35a5c86b36671b1b30d9a6b63581acd69a359ad35836c6b600
  decide +kernel

theorem part_lllllrrrrlrlrllllrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d636b4366c6c35a6c6d386d36369b036b1b661ce1cda3703669b61d3a3636706b4d68d69b435a6c6b4d681cda39c371b03a6731d98e36cc707933c98db361d1ad9b0e81b35a35a733981b36366b0d9c73072cd8d98d9b1b8761b336706e3638d99b035b1cb46cd86ccd9b60d9b1b360d99b3686cd8d9b00d69b2d98e35a61b34d99b386e46cb663680d9b4d86cd35cc9ad06d35cc06cd8db31c6e4c3699ac6b66c3a35b3870366b46ce6730366c6cd86cd8d9b03669b38e396396686cd8d9ae1b3361ad8d606b6668d6b4cd81b4d6ad0e6d00
  decide +kernel

theorem part_lllllrrrrlrlrllllrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrrlrlrllllrll part_lllllrrrrlrlrllllrlr

theorem part_lllllrrrrlrlrllllrrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b63a366b1d0e9d1ad63a0e9d1ba0da6d986b34db3606d36cd835b1a6b66c0738d66d0dd1cd680d6cc9ab6646cd8cd6cd886b59395b3630d9b19ad6c6074da365743a6d1b32da035ac6b1ad6361ad63635b1b06b58cd6b18da66d306cd634d9ac68d9b31c9b358d0da6c6b6360da5b1b4b61ad34d8d69a6c0366b1d1ccd63a1acd98e8d66cc741d3a3a7606b4d35b360d6c5cb6435b1a72d9b06b634d96cd80d69ad1ae4e1cb935b0e5b26b601ab671395b32395b36272b6710d95b3631b33366c61b32d9b18d9c66cd8c0da6d1b4da1b4da36a6b501b634e98db1a6d3435b19b26d33690d699a6cd634d6b11acd9a1acd635a5b1b4b00
  decide +kernel

theorem part_lllllrrrrlrlrllllrrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73364d69d1b363a0e9d0e71aea35b41b635b036a6d1ad94d6ca1b535a8d6a6ad641b39c39c73a0399b1ad8d8da686b4d699ac86cd99a36b0d9a6b3580d69b3638d9b11d3a1ccd6c6d0db1b906b3635b29ab50d5a6b1cad663656a0d9ce1b369b01ace66c366b435ac6d1b36680
  decide +kernel

theorem part_lllllrrrrlrlrllllrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrrrlrlrllllrrll part_lllllrrrrlrlrllllrrlr

theorem part_lllllrrrrlrlrllllrrrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x736370f30d9c6d8d8366c746ccd9c0d9b1b361d986cd8d9b06b4d8ec3671b36035b31b363666e06b58d9b1b3606b670d9b1b360d6ce1b36366c0365b8c791cb9386ce366c73836ce0d9c7363706d9c06ce35b0db383671b1b4366c6ad9b06b66c1b3635ce0d6cd8035ca6b46b535a1ad9935ca35cc9ad90738e9c3a71b4da036c71ad63a1ab51cd33535b1b361c7636235a669b36634d6b106ab4d66a39966a6cb4d4359ab46ad3569a80
  decide +kernel

theorem part_lllllrrrrlrlrllllrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cd8d8db30d99b36370366c6c6d986ccd9b1b03669b1b661b3369b06cd8d9b0ecc366c6cd80d6cc6ccd99ce06b66366c6cce701d3666cd835b31b36366d00e5ce361e472e71b0f21b38d9b1ce0db383671b3639b06d9c06cce5b0db30d99cb61b670366c6cb66c1b66c1b36365b360db3600d6ca6b651b362d6c86b664d6cc8d9b16b6641ce365743a746cae80d9ae1ad61ad68d6b072e4e5c86b63670e3a6cc635b361b361ad86b98d9b0f0399b3869b358d1b3666c398d9b34681b363364d9c5a3665b89b2d0d9b19cc6cd8cd1b3633a636719a0d5a6b1b2d935686cad9395a365b389b2d00
  decide +kernel

theorem part_lllllrrrrlrlrllllrrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrrlrlrllllrrrll part_lllllrrrrlrlrllllrrrlr

theorem part_lllllrrrrlrlrllllrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b8d6366746b71c1b38e396e3036d1b586d365ccd835b1b3399b00d9d33986cd35a746b3a0399b536a1d3636ca6b6506d36366e035ad8d86d46cd66a35ab41b395a6ac3669b38cd3656836c6b6680d9b1b333972359b074e35a6ccd9874d99a06d9b0d6acd81ad369b0d9a6b94d6835a6d1ad3981b63636b1b5836b1b356873680
  decide +kernel

theorem part_lllllrrrrlrlrllllrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrrlrlrllllrrrl part_lllllrrrrlrlrllllrrrr

theorem part_lllllrrrrlrlrllllrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrrlrlrllllrrl part_lllllrrrrlrlrllllrrr

theorem part_lllllrrrrlrlrllllr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lllllrrrrlrlrllllrl part_lllllrrrrlrlrllllrr

theorem part_lllllrrrrlrlrllll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lllllrrrrlrlrlllll part_lllllrrrrlrlrllllr

theorem part_lllllrrrrlrlrlllr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1acda743639789cbb11ad68e4e5b361b630d6b47272d9b30db181d3b23b1d980dce19cbb18e5d8c35ad1a73366cc36c61da3399b3661cc0ec6b661d35b300ed8d8e71a371a1da6c6cc6e3078d76839aecd039c35da1af06b4e4e7339835b1c9b4e67301b34eb61d86d68ec06db0f360e5ad399e078b5a733c0366c73670eb4366b875a01acdc71cc39c72d72730d6b4d039c72d99d0d6b8039ae86f81cc6cd8d6c726d399cc1ad34da6b40d6d8e3983cc7478cd6c733c0f16b636701b3366c6da1cd3700dcb46cd7346c1b36c7400d96cc9ce39c33a6cb99c1d365ccd81ceb60e6b581ce4d9c81ad64e7473a8674d73360e6b99b03761ba0d9a6b8d00
  decide +kernel

theorem part_lllllrrrrlrlrlll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lllllrrrrlrlrllll part_lllllrrrrlrlrlllr

theorem part_lllllrrrrlrlrllrlll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8e36c6d836c6d68738639c74e87368e23b1c6b9c35b06b4e67307358e68d7386cd8db0763671c0d669b31ce399cc39c371b361b01ab4d6366c66c9b333436719a732d1cd8dc34ec6366c6720d6ad3586ccd9c5b389ccb5039c74dab01ccec70d6b43669d8e6639a86b4d9ad1b1b35a30359ab4d46acd4d9c5a6a86d8d6ad3507700d9ccd1b359a86d8e36c70786d68dad0ec6763831ad70d635b1a366ccd86cd1ad70d60e999cb1b6338ec660d99a6cc6d3636673839b439b1cce61ce06d335a71ad386b3341acd3663666cce1b631b3970d90d9c6b98d60396b5a356b40db1a74c6b58d36b186ad4e999ca1b2d399ae61b1b35a3435acd0e5a6b58e4d6a61b36681e700
  decide +kernel

theorem part_lllllrrrrlrlrllrllr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ace5a36738359cad46b3996a0dac6b46b568d6ad40d6c5c9ad62dac46d8e8db1d81b634b664d9ce1b3866b639236c699d8c9b6636633b1a41ad3968d9cc395a9b632e51cad4e997280d9b1c6b365c8d9ad06d335ad1b6073398d8d6b19b49ad6336b11cb4e5c835a672d3a5c8d69ad00
  decide +kernel

theorem part_lllllrrrrlrlrllrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lllllrrrrlrlrllrlll part_lllllrrrrlrlrllrllr

theorem part_lllllrrrrlrlrllrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b5a39b0e6c39b1ac366ce61b4da1b5a37381b9c374e839c0dae61b636c1cdb06cdc366c1b366c369b436b1b60dcc6d9b07380d74c6e46d387368da706b4d730e5a9ae60e5a9ad9b078cd98d6cd80d6d1b4e6835a791ad3a1b38db1b0dcd8d8399b1b8d86e6c6c074eb0e9d43cc6e66c1b98dccd801cce671738e31ce36339c6c60d9b32d9a4d9a5ccd8c0d9b4d56a86cd69ad407533ac70d9b19b66c364367386ce6a0d69ab986b935c8399cc6cd8399b31ad8733663a1d8cd9a35b360ec66cd86b6701cd369369a6b4d06b3a359c39c6c6b9c1ae6c6c1ce3635ce0d738d80d6d1ad86cd373360d69a6e66c01b6535a8d6cd89ad9b10daa6d46b66935b348399d4ea1ce3a7400
  decide +kernel

theorem part_lllllrrrrlrlrllrlrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad356cc8d5d26ab6718371b68366731b6706ce398db306cd8dc36c6c365b6360d9b1b86d8d86ccdb1b01ae70d738d835b872e71b0365b8db06ce366c73606ccdc6d8366c6cd8e6c01e4e3698e5b363707661b2e6c6e0ecc0da9d1b4e1b3366c7360db8e0d99b3639c1b71c00d9cae5366c66cd886e3665b32738dc339c6e181b6b439b356a039731b8e33b2721d33c98e71b19b670d981cd68da6ae41b3635b06e33a35b236671ad0d9b1b86b9c1b3371b06cd8dc36c3666cd80e5b872d9c1ccd8d96cc1b3371b60d9b1b3639b03666e36c1b3639c6e00e66c6cb9c6c3b30d96cd87906d33663666ce39c1b71c1b38e71b836cc03a71b9936a1b5368d6cd89ad9c41ad8d9d3a00
  decide +kernel

theorem part_lllllrrrrlrlrllrlrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8db4366c366c6cd0d9b38e61b371b81b636b06d8dcc39c0dad1b5a1b38d86ce398d9c7306d9b0d6cd83a6d836c6d87380
  decide +kernel

theorem part_lllllrrrrlrlrllrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lllllrrrrlrlrllrlrlrl part_lllllrrrrlrlrllrlrlrr

theorem part_lllllrrrrlrlrllrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lllllrrrrlrlrllrlrll part_lllllrrrrlrlrllrlrlr

theorem part_lllllrrrrlrlrllrlrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8cdc73706cd835a6b51b4da1b8e60da746d386b63ac35b1b581b36366ce06b4d669ad34367663b20d66b1ae35c0366c738d69d071b363746e8366d81d368e5b50e9b472da8366b86cd701b4e3668d6c6d86b58da0e66a6d335a60d69ad8d35986cda6c1acd8d71ac03d196d8cec6b9874ecc0d9c1aad9b13c8e9b31d6366c1d363a6c0dd271ad8d6c369ad80d6a746d398d4d69ce1b236731a6ce63606d3a3a69b63476336c68073a743634dd1d3b3074d63a733607370e703665e49b6646b98f21ad3a369d035ac6d86b58d6c1ad8d8d6b1b06b4e35a9c3699b4c1b358e6366b1c8d9ac726cd6390dad361b661b66373039a746d34e86d34e8da69b400
  decide +kernel

theorem part_lllllrrrrlrlrllrlrrrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad8f30d6d360e66c6d986cb66c6c0dcc6b4d686b63b30e71ce03a75b074d96ccd81d6b0e9cce700db8e1d1adc6c3c8763a39e0d9c3666cd8e70738d81b5b0ec8d96b61b660d731b361acd5b3839c6c03665d26b66c46ccba4d6cc86d3a35a740d9b361b366c1ad9b0d6cd81cb939721ae6366c35b0d731b361b60d6cd86d361ad9b06b66c369b0d7380d99cb8731b3399c3986b3666c398d66ccd87301b363366c6366c66b8c366c66cd8c6cd8cd6c60d9b19b631b36336c61b3633b18d9b19d30357326ad46cb66c6365b3886cad9b18d95b38c365b3631ccb66c600
  decide +kernel

theorem part_lllllrrrrlrlrllrlrrrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d369b0dc9ce39c0dd4d6c0f46d7307a8399b1a7670d91ad8b669b86cc1ad8d3d86cc35d635035b386b67076635b306b4c6e63670d730dcc6cd86b60ecc6d361ad9b06b670da6c35b360366c731b398e61ad98e4d9b31c80d99738d89b646cd39b0d9c3669b361b383669ce1b31ad39c36606ccb9c6c4ec8d6cd1b361b3668d9b06b636635b1b301b53a39c6c69b8d8d1ce39c3639c6e1b035a9d1b3639c366366c7386cc39c7386c7339c3600
  decide +kernel

theorem part_lllllrrrrlrlrllrlrrrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrrlrlrllrlrrrll part_lllllrrrrlrlrllrlrrrlr

theorem part_lllllrrrrlrlrllrlrrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce70f1b31ba3b20f1e8766c39d700d69cba61ad399cc0e9b51b4d6a86cd8369b1ae70d6ce06d721ad39a6c739360d69acd3669a06b535a3656cd8d1b2b671a0d5b1cad1b32d6c6c36719ad8d80d9d4da87336ca6b94036746ba1aba36cc366746b6701ba36d0e9ad9b074d733601ad3c99e4c366c7638db1d01b8e5d0e71cb6a0e6c73607335ae1b358372e4359ce4cda61b36666c8359b1b32d98d996b06ad35a366c66d8d1b3633981ada6c366b535a00
  decide +kernel

theorem part_lllllrrrrlrlrllrlrrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lllllrrrrlrlrllrlrrrl part_lllllrrrrlrlrllrlrrrr

theorem part_lllllrrrrlrlrllrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrrlrlrllrlrrl part_lllllrrrrlrlrllrlrrr

theorem part_lllllrrrrlrlrllrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lllllrrrrlrlrllrlrl part_lllllrrrrlrlrllrlrr

theorem part_lllllrrrrlrlrllrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrrlrlrllrll part_lllllrrrrlrlrllrlr

theorem part_lllllrrrrlrlrllrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b66d8339d3c8dc9b906d0e6d8da1c6b97239c9cec46b68e4e5ad876303a7474e80ed9b0e39c6c35b986c1db386c738d86b6c36078fa0f1f40cdc74ec1ad68f275a06b4e99d68c1cf60e9f20d6c6cec78072e4ec67630d6cd1b66878cd9cc6db0d83c673398dc700ec761ad71b60d6ce36c00f1f41e376a07874ed0da75a0dc9b67306b3939b3980e66c75a38eb4780f61b6c1adb38396cd9e01b363b1d86d9c3b403969b638db1c1da3c3c673398dc7078ce6731cc0763a396ce36c1cb666d8003736272e6e1d3b0e9d81b81ad99367385b5a8e6b660e9d9874ecd80da73900
  decide +kernel

theorem part_lllllrrrrlrlrllr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllllrrrrlrlrllrl part_lllllrrrrlrlrllrr

theorem part_lllllrrrrlrlrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllllrrrrlrlrlll part_lllllrrrrlrlrllr

theorem part_lllllrrrrlrlrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ea7942da674e8dd0d9b0d69b51b360d9b06b4cd9b1d3361acd58d9b06cd81b4e6366399cc366c6cd87336366c1cd8dc0d9b1b3361ad86cd8d9b0d9b1b360e71b01d99b31b0eccdb18d60d96a6d68d9ad8399b0db1b61ce06ad4db1b661b36361b3637006cb9c4d366ad47361b6361b30d973899b36366c36c6c358366c6c74e8e9d0d6c1b3586ad4da366c35a9ad1b360d9b074e8d8d8e9d1ad35a1b360d9b0d9b1b361b36366c1b36036ccd31b666c61b4d39b1b1b6361b3435a66cd8d8db1b836601b9c6d18d7339c3836c6da980
  decide +kernel

theorem part_lllllrrrrlrlrlrr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1eb475a0b99ce36366c6c366c1b4cd9b1cc6cd8d9b06cd81b639c36636c67360d9b1ccd86d8dad0e7036c7386cc733986ce36c366c738369b61ce01d69a8f339358365b26e36d0d9c36cd1b5a1cd81b2d936b46cd686cd86d68dad0e6c01ae4ce6c6c6e361ac35b271b36a36c36c6c358366738d86cd1b38d8e71b0d9b073363746c6c366c366c6ce1b4da366c1b3603ad26e5a61ad4d99b31b30d9a6cd8d9b0d9806ccdb1b472db0738e5c0e6738da70e71ce0366b6394d86cd6c99ae480
  decide +kernel

theorem part_lllllrrrrlrlrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllllrrrrlrlrlrl part_lllllrrrrlrlrlrr

theorem part_lllllrrrrlrlrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrrlrlrll part_lllllrrrrlrlrlr

theorem part_lllllrrrrlrlrrllll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b36c731a366e19d36399ad583b035e3c34c6cce9d1b4dac1b8e26f0c0
  decide +kernel

theorem part_lllllrrrrlrlrrlllrll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74e8e70d9b0d69cb46b4d6874d68e7036b1b5873835a6b46b4da1acd8d69ad06e360e99d31b361ad3535a6a35a6b474e81ce361ad4d66b0d9ad60e70399b1d933b261d3398ecc71b670e06cd8d68d66b906b334d9b1b86ccc6ce3350d66c6cc738dc3b0d9c730d9b1c6ccc0d5ad3351ad365b31a6b4c06ce366d0d9b3836b1ab5a1cda06ccf26730d9a6d98e3698359ac6b61ccd68356b3346b4d999a9ab06d4dad03669b3586cd9a1cda380
  decide +kernel

theorem part_lllllrrrrlrlrrlllrlr : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x72d3968d69cb435a6b46cd6835b169b2d1b2cd961b4b4d968e5a72d039d1b0d66b35a1b3586ce0d59ad31ad335a61aad58d69a9ad3506ce1b3636c30d9b1d33a61ccd8e99d306b358d68d9ac6b606b367199aa3569b3634d4e6660dac6b55a06cd6366c39b46c1acce668d9c74cd8356a6b46b35366c0da9b561ce0d9b1ad8720
  decide +kernel

theorem part_lllllrrrrlrlrrlllrl : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lllllrrrrlrlrrlllrll part_lllllrrrrlrlrrlllrlr

theorem part_lllllrrrrlrlrrlllrrlll : start.l.l.l.l.l.r.r.r.r.l.r.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce366c36cc3969b0dc6c6cd872d9b06cd8d9b0d7380db1b1ad86ccd9b06e38e39721b3639b0d6cc366c6cd839b1b86b61b38d9b00da71b1cb66c3c8e5b31d06cb64e8d98d9c6cd8dc1ad9c1b38dc6c36ce00d96a734b91b335ac707334db1a9cd0da6c6d8d9c639a0399a73391b93398db19b306b4d68d69ad06ad58d59b2b50da9ab5680
  decide +kernel
