module

public import PeakReview.Proofs.MixM1.Part0018

/-! Mixed root 1, leaves 372285 through 391978 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrlrrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ae636c366e63730e61b367303b63a1dc3b0d66d03c7a1c6ec70dd8ec0ecd8d8e71d8ec1b7601e635b1ad86cec36767003c9e4f383b63a1d7986c01e70e3b1c39c6ce367071ad83cc6c6e1d3a3671b383c8f45b03ad169b3474e67382eb613b1d874ec1738d21ad3668d69b36169d8ec3b1d0ba71407cc7983ce0dce1b1ec7835b1b361cec367603763b06cd8f4e80793c8e9b63b0d746b81bb1c39c7900d9a6b51b3356cc1ab5356a3b2b1d5403ce1d86cd9b0d730763b0d9ac6b6072de4f2e701e0d9b1d9b0b9c73835b0738d731c6b9906b9c4cd69d38e98b5436a66b4d9a03b19b3d38dc70793960d7c8e06cda8d9cc366c753a00
  decide +kernel

theorem part_llrlrllrllrlrrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e4f23b1d86cd730e71e381d3a366d86cdb00d74e3a71e386cf4703a71b36c367300
  decide +kernel

theorem part_llrlrllrllrlrrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrllrllrlrrlrrll part_llrlrllrllrlrrlrrlr

theorem part_llrlrllrllrlrrlrrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72de1e0f93c8761b3c70dce03bc8f46e43d30772e46e79306cc1de706c6cd9c6cce0e738d6701ba3639e46e71ce00d6e71ce0f38e4399d9c3395a83ca7991b366c00
  decide +kernel

theorem part_llrlrllrllrlrrlrrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1eb63639d86e07939c7b1d8076cd8d8d9b1b036cd85b3358d99b301e66ce0ece3761b03d3c874dad8e366c6c01cd9e706e1b3a360d6cd85b368d9d0d9a6cc0e6cd39c6c31d9d1b0ed34d83b16ccd9b06d8b56b403e5c86d9d1c6cce073b31e43a5d9b1b0ecc00f9c16b71c3e2d98771b1d8f0dd803d3b206db1d83679c0f386e0e6ccd9a16cd8d9a6cd07a2da83c9ce3d381e70d87668b66c6ccd983ad61738d66b00d99ad35a174cbb1c46b57286b58e9c7382e9ccd84d731d874ce98ec1ad62763b3835ac766821d2d66c6ce0d6ce39c0d6cc5d9b09d8cd66b0ec64ece1e617668ea200
  decide +kernel

theorem part_llrlrllrllrlrrlrrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae5ace1b0eb97380e5b386c7671b1ec703c9ae363d8e807937383cb67079c7900d6cd8766c1ccdc9b9d06f4e0f28366c6e71e43c9b00
  decide +kernel

theorem part_llrlrllrllrlrrlrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrllrllrlrrlrrrlrl part_llrlrllrllrlrrlrrrlrr

theorem part_llrlrllrllrlrrlrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrllrllrlrrlrrrll part_llrlrllrllrlrrlrrrlr

theorem part_llrlrllrllrlrrlrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e4f4e1e1b9c37383ccd71b079b36036b9877383b9c01d8ec366c6dc3706e70d8ee706e00dba6ecc1e0e99dc3b0f61f03a6e8dc00
  decide +kernel

theorem part_llrlrllrllrlrrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrllrllrlrrlrrrl part_llrlrllrllrlrrlrrrr

theorem part_llrlrllrllrlrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrllrllrlrrlrrl part_llrlrllrllrlrrlrrr

theorem part_llrlrllrllrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrllrllrlrrlrl part_llrlrllrllrlrrlrr

theorem part_llrlrllrllrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrllrllrlrrll part_llrlrllrllrlrrlr

theorem part_llrlrllrllrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e8bf873878f03e387c69b31e336680f8e39c6c1f1b1cf03b3363666c03e31bcce60771b1cd83bc3707666cc73366003c71a6dd3a1e66ce1b36366c06d8dad366c06e66cd83ce3c707666c6cce6036d875cc6cd9800fe31ccf331c1878f0dc3799e383ce39c1d9b037361d730ecd80f31ccec706d9b0f2e61d9b000
  decide +kernel

theorem part_llrlrllrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllrllrlrrl part_llrlrllrllrlrrr

theorem part_llrlrllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlrl part_llrlrllrllrlrr

theorem part_llrlrllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrll part_llrlrllrllrlr

theorem part_llrlrllrllrrllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e70f383666cc3671b61ccd8d6c18d6c739866ad98b50e66733466b64b1cd943ce1dc1b3359a1cd363670da734738c35b270739c37383a4e99a6d368e6161ce3539c6c8ce669b4e361636b649ce2e40d6ac356cc5d274a69d334d5a6b46c2e99d6958c4d973345a3a561ab598ad2d9a6a6cd8d9a16d526ad6629d4aa18e6d16a6d1b351ad8e6730cd5b316c8da6e28e66ad92b0746ad598ea88
  decide +kernel

theorem part_llrlrllrllrrlllllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6f1ad60de0ec6cd8d9cc31b6c43e1d3b8366c733981bc6b581d69b360e66ce1ce371b063b1ae3674303566cd3435b3172e989d2d1b1ccd3671b0bb31d1b65b268ec1356cd175a88ea5ae49a1d3b0b9394ea54ecc6d98751b89ba2c6b34d9a6ac2e4ea50748
  decide +kernel

theorem part_llrlrllrllrrlllllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ae9598ea8
  decide +kernel

theorem part_llrlrllrllrrlllllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f383dc0dc7635d039f8f01ba3c9c0db1b61ad726873c3c3a5e0db50d9e37135c80f91b370bb34db301b5b313cda1d6b406d6c4f48ecce661daa1d6b0d41d935d1dce1e700f98734dc2ecd366cc036cd3626ad6c479c66e30ecd3366c683b3399876a806ccd699b0e5669b4ec2e4e53a9580de1b1ce71c3707cd83760ee1ccec1e39c701ab66359a6cd3506ce2f38635d90e97a270e787474e63d41b362f3886b62eae684f17a9035a8d6cd1b3c668750366e91b1cdce237270746bab6688f17a90d6636766c6d8741d2ecb668878bab648d60ea1b34dad2746c2e99b5b1749d28e846f383b1e0e71cc37986ee073c8e703599accd350f19b1ad1d33c6366870d9b1b4d1d3c36399b0746ab5a6a20
  decide +kernel

theorem part_llrlrllrllrrlllllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f0d8e6cc6e60f706f07638e6e3035b31accd9a6a0d9d8cda1b356c9ca1cbb835cc5d6b03a7630d9d6b0e64d5c81ad4ea0d9b1b8d86cd8db31b81ba874cd8dc5d89ac6c2e9ad44366793345b34e5e91c6c26b52d7246cd8d5c9a3b1e1b1cd4dc83a8d56cd351359a6cd351720
  decide +kernel

theorem part_llrlrllrllrrlllllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrlllllrrlrl part_llrlrllrllrrlllllrrlrr

theorem part_llrlrllrllrrlllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrlllllrrll part_llrlrllrllrrlllllrrlr

theorem part_llrlrllrllrrlllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e70db38d9c366c6cd80e74e366c733980f3398e71ce0738d9b0e71e360ea67663a075a6cd8399b38738d9b060de6c6e4dc1f0d8e6cc6e01e7c0e5b38dc70d9b1b370079c738738f1c0e71e3c1e3c781b63b0dac39c6d86b6680f3398e71b381ce371b0f1c6e3703a9ab59a00d66cd174a6c6a7336639c6e382d973345c8dd26ca399d52a0
  decide +kernel

theorem part_llrlrllrllrrlllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrrlllllrrl part_llrlrllrllrrlllllrrr

theorem part_llrlrllrllrrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrlllllrl part_llrlrllrllrrlllllrr

theorem part_llrlrllrllrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrllllll part_llrlrllrllrrlllllr

theorem part_llrlrllrllrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6f1ad683783b1b3636730c6dad10e738d9b1cce606f1ad681da6b60e66ce1ce366c1ad83b1b3636730c0d6674b34d0e6731ce367066ad98b91e937146cda9586ce366c366c6e4d83d43a66c6cbb1358d85d36b08e6731ce367066ad98b90ea5ad49a6b34d9a6b0b93a941a366c6e4d1bc3636d689b906b46ccdd2668d56cacd0c39b45ad89cb1d4b346d8dcc3a3999ce3a139b45a8d99ccc5a6c19ab5663aa26b339669a8ba50
  decide +kernel

theorem part_llrlrllrllrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrlllll part_llrlrllrllrrllllr

theorem part_llrlrllrllrrlllrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce3639c6c3a36cd1d1acd9b0dab07436673345b56a88d6a5ae926a371ce1b8e706cb99a1ace9e1e30db3439d1b3a706cf19b03a6756381ce363c71ce0d6a35b31b34d399b1ab061b3366c2e99b5c98e84d5b317a883cd8761aad69a874ec2753cc38e46cd35399b1b30cea4d6a94763c3669ad1d336366a0f1c6b543b1d86ab59a1ce2399cc6cb46cd8d96c86b55386ab669a89ad34e669ac2e40
  decide +kernel

theorem part_llrlrllrllrrlllrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f8783b1e1ce39c371ce0ec7603b9c3ce0739372399b1ce361b668ecd803b473987637341ab98d666ce3506d8dc36761b2db035a6ba60738e71ccc738e5c839c6cd35635b1b2d40ec71b3636639b1ad07638d56b4d00f272dc738739c1e381ee1e0e9c738e639e1ce0ed1d80738e71b8c738dc60dc73a1b39c1b6370dc70da6d86e3701e6cd61b66c03c71b4d70da6b41b33668e71a738e6072e6c72d1b396c8399ad356366ad400
  decide +kernel

theorem part_llrlrllrllrrlllrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrlllrlllll part_llrlrllrllrrlllrllllr

theorem part_llrlrllrllrrlllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7a3de1e037cc0e5d9cc6cdc06e9e1acd9d01db1b9839c6b1ce35a1d4d83ba1cce8e71d8307ccd70dc6b40f1c76746ce700ee70f381ce3a68dc734365ccd1d3b01db1b9839c6d8738d61d3a00
  decide +kernel

theorem part_llrlrllrllrrlllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrlllrllll part_llrlrllrllrrlllrlllr

theorem part_llrlrllrllrrlllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e783e0e72738736c8d9b06d3d8639b646b603c6d1b8ec6c1cf1b41ab6366c5d90da70ec6e1ce3a3e06d365c072d9d31ad3586cd8e71cc0371cda1ce741b64da398fa1b46d64e83673361b366c06d39b0ec6c6e0da7361d3639b80e9791c6c6b62ec8d7a43983b1e1b34d58e66c6b3500dc6e1cdc1b339c6c1cd8e6c36c6d8371cd86d8db039c69d8e8e60738e639f0738356cc3678cd86d61b3b1e1e30db341ae907366c36cd835a6b46ce526b4d68d9b10db361d6c1ab4cd69a9a8366d3687366c1acd3535a6b1b2b21cd68db343a80
  decide +kernel

theorem part_llrlrllrllrrlllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1e3c7439e3839c6cd873366c1cce6c36c9e91b36036c798d87363706e368db1d8d81d2e4e36365a74bc874c1e38d9a6ac74cd8d66a039b1cd86b51b635b0ec70dc6d86d8ec0d5ccc1e6c3b8399b1b34738e635a6c0db34761ab59a0371b1b8dc1ad46b66c3ac366cd86d9a0d721ccd39c6c33cac66d5a728e846d369ad0d9b3683569a9ad358e564366ad1cd9a1d50d9b1ad346d369ad06ad661ab66a20
  decide +kernel

theorem part_llrlrllrllrrlllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrlllrllrlll part_llrlrllrllrrlllrllrllr

theorem part_llrlrllrllrrlllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f393b0372e71ce31b8dc603cd68db41e32f1e1e36c1cf0e6d81db0ec072e71b8c6e3718371ce8739c1b6370da6c3c6d1b63701db361b66c00f9c1bce4e81f31c39c78e78370f183b8dc4e721b70f0f1b46e37078e3c6d03d9b0ec00
  decide +kernel

theorem part_llrlrllrllrrlllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrrlllrllrll part_llrlrllrllrrlllrllrlr

theorem part_llrlrllrllrrlllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b33e78e1b9c07b398dc73807c78373c1e7072d364da727320f9c3b81b8e70e738365ccd1ce01f70ee03e738739c03c9e70ee0e9c9ce273939c41ee1d839ce1b9c1ce3639c730e600
  decide +kernel

theorem part_llrlrllrllrrlllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrlllrllrl part_llrlrllrllrrlllrllrr

theorem part_llrlrllrllrrlllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrlllrlll part_llrlrllrllrrlllrllr

theorem part_llrlrllrllrrlllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6fc3e07cd68db403f13ec78039eb6367303da6d8073e730f3b1c076cd8d9b006f383dc0d9b1b39c1ce38db0dc6e1ab980e5b39c39ce06d8d6c3a6ad6a0378e1e781b3635730e6c6d39c074d6a8d9ac73399a1ab6681ae63599b38d60cec761d3a1ab5a20f871cf870f3e03c74e1ad3ce1c1e3c367b06bce0073ce0f7036731b39c1b8e36c371b86ae601dc3c39c9cd361ce39c6c0d6cc72d335c9a878e3668e71cd8399aa764e36680e6c6e1ce35c39b1b381d35aa1e33b1c36727339686ad6800
  decide +kernel

theorem part_llrlrllrllrrlllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x78bf3d07c07dc6c7c37007c70fcdc1e7a007c7873e703a6e0df21d3a03c71be1c3cf80e786be0d707ce0e371aee0039739a37341ce366e0f9871ccd83a6726b46f4398eb19c86ce98d9e668f201dc3c39c73361ce3973035b31ad33969a8738d9a39c738366a733600ee73a1f1c07bd0787cc3c36c6f40e7ce074e7007e1c39e1d3986e39cc1ec33670e99d6c31d68f3360399eb0e1ec3cc639d40396e35c8db41b371b87468d6b62d0dc6ce36730de81b399ce1d1a0dc74e1b3b1d81ce3a636763a000
  decide +kernel

theorem part_llrlrllrllrrlllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llrlrllrllrrlllrlrl part_llrlrllrllrrlllrlrr

theorem part_llrlrllrllrrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrllrllrrlllrll part_llrlrllrllrrlllrlr

theorem part_llrlrllrllrrlllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1be8ee07703e78707d3cc0378db06e1cd99b3a136d21b9e1ad36730378da0ee8733a39c70c7359b3103ce70dce06e36639b23666cd1b3536b4075b87339c0d99b361d8e1ad4d5a81b58e3731b50cd69ae918f3879c1b34da366c6b41d63b43a8798f30d5b30d907cf077037274733639c730db3475b00f8e70e7381cd8db0e4d99b346cd4dac03731ad61e68e6ce074d6a873398e99b8e838763b0dc6c6cd873639983b1d86b33669a83b8761b333669ac1d3b0e8074b5a4cd8d99b345d33ac709ad4b46b0d66cd15ca6a9b58ecd0e8d9356d14d5acc5680
  decide +kernel

theorem part_llrlrllrllrrlllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e3c366c39e1b4d835b26ab69a8371b1b1b8dc3661d1b536b430d6a5ccce71a26cd98d9b3436a8d5ac435b25ae9274b46cd358d9b1b3433a9356b31439e1b4da1b8e9b41b34db271b0d9ad1b36681e36370da72c36c76386d8d5c0d96cd0ed1d86ab59a06ccd9a2ec71cc6d8ec39c1d0e6cd86d9b06b34d9a6a1cd4dad0c1b3371b0bb19b668e84d5b316ba62366c6b4d1b3635a6b41ab5986b3369a89b34d4d9b1ad0ba40
  decide +kernel

theorem part_llrlrllrllrrlllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f1c3c71ce8e71b0e71ce380f9c3b81b9a3b0e71b1ce3986d9a3b00ec7878e8e66c39e1b8c1b8e70dc73c0ec70da6d1b1b6368e986cd68e6cd01b9c3ce0e6c6cda1d34d9b03c6c6d361e3a36c6e06cce99a1e38d669b4d40379c738c6e37181f1c3b1e1ce39c371ce0ec78072e71b8c6e371839ce1b70731b8db0da6d0f1b61b636836cd86d9b00ee1e1ce8e66c39c6e381ce3c6c371e368369c6c6d8dc3a60e66cd5a366cd400
  decide +kernel

theorem part_llrlrllrllrrlllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrrlllrrlrll part_llrlrllrllrrlllrrlrlr

theorem part_llrlrllrllrrlllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6f9837a0f66c6ce606e71ad366c07b1d839c7386e39c1cce60f3a1ccd98e71cc307b39c39e380f66e1b3980f70ec1e3c70e78e0d666b4d41db1e60e71cc738e70753600
  decide +kernel

theorem part_llrlrllrllrrlllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrlllrrlrl part_llrlrllrllrrlllrrlrr

theorem part_llrlrllrllrrlllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrlllrrll part_llrlrllrllrrlllrrlr

theorem part_llrlrllrllrrlllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1bce0f71ac735a078e39c6ce8e66d803c9ee68ec0f66c6e358037b83c1be9b41ee01b66e1b39c0e747a0eb8d9d06cc3a6b598674ec370e91adc50f39c39ce06d8db0e71d1ce3a81b67386ce7039b47a06ce639ce0d59b4d46cd8dcc0dab66a383a6b54674ec363900
  decide +kernel

theorem part_llrlrllrllrrlllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1fc3c1ee68ee00e7f0e039ecd8e6c0f69ad806f6c3dc07b36366c01f0f839b1b9873639c3c6e1ae380f1e706f4e06d8d6c35c746ce3a03b8770738da6c39c6cd81b34e8e6c73835aa6ad9a06ce639ce0d9c761b38dcc0dab668c0e5dc3b83d8786e35c1f383c371af007b83b8366c73986e3636c3c7386b8e01e38e71cb61b8d720f1b1ae3878e366b81ad33ae1726b4399b1b8d80dce1dc1cd8da730e69b4d81d35aa366b1ccd9a1ab66800
  decide +kernel

theorem part_llrlrllrllrrlllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrrlllrrrl part_llrlrllrllrrlllrrrr

theorem part_llrlrllrllrrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrllrllrrlllrrl part_llrlrllrllrrlllrrr

theorem part_llrlrllrllrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrlllrl part_llrlrllrllrrlllrr

theorem part_llrlrllrllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrllll part_llrlrllrllrrlllr

theorem part_llrlrllrllrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b9d86cd9a6b1b3636681ce39d1ab59a06cd8f1c7387b83c39c1ad435b1ce3639c7308763c36f44d8db589b4374e89b1b669cce6136da2039c6b70d99b1b33660366c7d3c0f703d5b21c3f1e07d3cc07b34d9b03d680d99a6e9363581b363c71ce1ed83c39d06b500
  decide +kernel

theorem part_llrlrllrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrllrllrrlll part_llrlrllrllrrllr

theorem part_llrlrllrllrrlrllllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b5a4dad23636c9b66c47383a36b4b4e94746b596a6cd8b90eb04e669b4da36172f4a988d9b1ccd86b6367306d51b4d366b09b34d4d9b1b342ea90d5b31749d4a6ad3359a9a8b3aa50f61b66741cda1bad0d86ad9873b1b26d90db3439d631b60d7486d368da636c6d86d3683a8db362e935a51d1b366c746b26cd8ba436cad411b366c36cd835699ad358d5439b3475b075435b1ccd86d367306d51b34e6b08738d8e71b0ba99d9384d99b4e3616b92366c6b26cd8d9a466ab5a626ad3366a6a8b40d6b0
  decide +kernel

theorem part_llrlrllrllrrlrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x79b1a9ce3643c6e1ce278f0e5c86ccda71b08ee1e1b33366c686d398d98dc6d1cc8d6c9c0e71a738c6b365874da398f1b47382ea4738d4e71c8ce669b4e36160f8e39c4f1c6e21e3c39723d86b90da6d1cc6d8da369b411e38d9b1a9cda3990dc6d1ce278da39c47334da746c341b8cdc63996738b0f1b61ce1e3b0e705b2e6688e71c9ce391ad926d368e636c6d1ce83a8c0d669a6b64ae94d63560
  decide +kernel

theorem part_llrlrllrllrrlrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrrlrllllll part_llrlrllrllrrlrlllllr

theorem part_llrlrllrllrrlrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e2e66730e6731ce1acb66a683d686d873686e36c1b2e668739a9b0db3437631b60d6835acd68d64d9b1a8755b34c1d8e35699b34d50e6703999d1ccd89cda3639b4730ba5d311ce35a8e64e69b616b20f327669cc1e38b66d1b1b4e83761b1d4ce981d9a9c3b33835b3635a4d9b1b21d56cd301d6396b439c7386ad91d33630d6b361e1d8e35aa39903566b64ad35a54d0
  decide +kernel

theorem part_llrlrllrllrrlrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x79c731e39839c787c373239c3d987608f8f0d68f1e1b41e3c36723c6ce436b626d1b1b99368e7043c71cb358738f0b9c6738c473639b0d966e2c39e1ce1cf0e705ab99a20f3387c7191e786d1ce360e6c786e36c39b436d86da08766c37339236c71b8b3c5878e39c2e71b1ce3840d96732d16ad929d4ad46b4b34738b4ec5a3369c69b368e614e66738e15ab998b0d9b1729ac0
  decide +kernel

theorem part_llrlrllrllrrlrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrlrllllrl part_llrlrllrllrrlrllllrr

theorem part_llrlrllrllrrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrlrlllll part_llrlrllrllrrlrllllr

theorem part_llrlrllrllrrlrlllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b662e93a536aa56353699a6b64bad913a5c8e6172eba4ac626cba668ba46cd354d9b1b2ce50baa4daa51ad4acea950
  decide +kernel

theorem part_llrlrllrllrrlrlllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b9c39c9eb0d83c7a30d5a6b98bb11ad3a1e370dc7174c369d2e41b36399b0d9b1cce6039c6cdd9a7407370dd1bc07339b81cb9358d8d72762ec86b4d074cd9a6a9ccd8d66a03d6c1bd0736b887cc3d9b03d61b99d01ab99a1bb835d5acc0e9ce35a8db1c60d9da711b65cd16ad920d9bb34da06d93b34d9b06b56cd01ba37836d8e3a369c40d96b38d06ce99e70e836ce9839c5ae26b8b1d2ac738ce7139d85b88e5b4574a752b036cd8766c1aad95a680
  decide +kernel
