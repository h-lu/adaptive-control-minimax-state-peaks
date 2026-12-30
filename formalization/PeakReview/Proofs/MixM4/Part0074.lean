module

public import PeakReview.Proofs.MixM4.Part0073

/-! Mixed root 4, leaves 1453658 through 1473338 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrlllrlrrlrlrlrlr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x72e633b1d9b0763b4c1b336c3666b60395b326b651b32d9b1356cd8873636c39b61bb01d4e8d729ae50e6c6d86cd98e7300ee6b60ecc35ce1d6c6c0ec99d9b0e06ccd8bb36136c6c5ad9b08db1b33586d8d6c0ecdb05c9ad8bcc4763b0ec7603b1c5d3a39d8278cb9d1ce84763b0bb1c763b04ec76174e3b1d821b34d9acc3666cd60d9a6d9c356a61b336c6b480399ce1b91d3b30f1d983666b86cf3806ad935a8d96cc9cb6643a66b53a0d9c6ce1b4d8e6c6d8075b1da6c1b33c3cd81d9b0e3b61d90366c5ad9b09b362d99b11b6356c39ad81ad8bb1366c5d9c23b1d8763b01cae71b84d5b8e23c785ce3b1d82732e673a10d99b346cd986ccd9aa366cd400
  decide +kernel

theorem part_lrrlllrlrrlrlrlrl : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrlllrlrrlrlrlrll part_lrrlllrlrrlrlrlrlr

theorem part_lrrlllrlrrlrlrlrr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b3b0d9b0e71ce83a67638673b0dd072ce963746e03a5d319d33663a99b30d6761b3360366b1ab86ce370738da7438dd86e0e5d319ba3701d8ce70d68e96758764b3b06cd6366b00d6c5b358e6639c6e07b1c73a1ad81cce6368d674b1b361b8d60db3a3670e67300
  decide +kernel

theorem part_lrrlllrlrrlrlrlr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrlllrlrrlrlrlrl part_lrrlllrlrrlrlrlrr

theorem part_lrrlllrlrrlrlrl : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrlllrlrrlrlrll part_lrrlllrlrrlrlrlr

theorem part_lrrlllrlrrlrlrrl : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e9764c4bd698ced870da18ce66ad91ccd56cd8d81b339366c6d6c606ccda1aacd696cc9ab2d94274d995b36360db332766c6c0db1ada61b356cc0d9d1b3686b63560d99e6361b334f70760766c6c3ce39c6c06ae5358e5c9b4365ad30d6c6b61ccd86d8da396d41ce39c366c366e1e86ad436731ad86cd8f0d56ca01b4ec6c3b30d6365b31cac6cb66365601b64d74d83a9d9983a98dd8e26ec644d5cc6ae61d9a3b3607668ed83741e66c3e3399b03b398d687671b361b06d99acd639c73803a9e51d9b0ec3ce39c360eb61d879c738733980366cc9ab66c1ccd8d56cc01ad33b0e6359b84e95ab6520
  decide +kernel

theorem part_lrrlllrlrrlrlrrr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8e3b1d0d723a66ce1cb3b306ccd8d66cc0db2d8ed0d9c6d83a761ba80d9d1acec1d33a61cb3a58dd86e8399b31cb3b01b4b671ad86ccd961b63b0d67600ece89d46b59b1b361ce3703d33a6340d6ad49aae5355b32371b4db0355a9b60e96d4873a333cc7361ace8d9d81ad8ce6c0d5a9b2b651ce36c6d81b2b94d65b388e71b636c06b5a356ca3671b33661b3598074ecd0cd69b9c0dd1e4e8e9e9c03a5d1d983665a96ad94d5b3223b346db074eb069ad8db0da66ad1cb581d98ecd0bc4ee1dc1b6c3b601b33cc36c79c0d7361b3c70369cc7660e5729b2d39c5a1b36366c36c6b46d8d6a06b8ad9cc5a35a6c6ccd9b0d5801b63a3369b60e59b0d5a5a6b523b25d1d6986cd86acd356ca20
  decide +kernel

theorem part_lrrlllrlrrlrlrr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrlllrlrrlrlrrl part_lrrlllrlrrlrlrrr

theorem part_lrrlllrlrrlrlr : start.l.r.r.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrlllrlrrlrlrl part_lrrlllrlrrlrlrr

theorem part_lrrlllrlrrlrl : start.l.r.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrlllrlrrlrll part_lrrlllrlrrlrlr

theorem part_lrrlllrlrrlrr : start.l.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1abcaec71852
  decide +kernel

theorem part_lrrlllrlrrlr : start.l.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrlllrlrrlrl part_lrrlllrlrrlrr

theorem part_lrrlllrlrrl : start.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrlllrlrrll part_lrrlllrlrrlr

theorem part_lrrlllrlrrr : start.l.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7ca2adb46c5d3295b293ac8
  decide +kernel

theorem part_lrrlllrlrr : start.l.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrlllrlrrl part_lrrlllrlrrr

theorem part_lrrlllrlr : start.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrlllrlrl part_lrrlllrlrr

theorem part_lrrlllrl : start.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrlllrll part_lrrlllrlr

theorem part_lrrlllrrlll : start.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8da9b43746c371c33566b1acb3561b4ce61b5a36b436135a6ad43555b2a6c3572a6b512d66a6d2ce51cb46cd68d9b0d866c6b3568d6c35a69ad46c2c6cab3551d3a2ad3a7455a24
  decide +kernel

theorem part_lrrlllrrllrlll : start.l.r.r.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrlllrrllrllrl : start.l.r.r.l.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d639ae0d8b9b86e139c6c5ce239747718bb24764bca36d36345b9b1b086b968e7485b4f25d4372b46e71c2db320dac7397409b58d6b436b26d42e9d1d36b210e9b51b7286d636ad06e385cce39c26b999936ad135b3626b59b10dab472f20dac74ba1d3a0b69c71ad693610
  decide +kernel

theorem part_lrrlllrrllrllrr : start.l.r.r.l.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b35a35c5ab90d5a9ad1ae2d5c839d2e86d63b16d40b6a6b4d9686b4d68d5a9cb41b68d9cd5a8136e172366745b38ba46cd8d62db1b11b6362d9a5c365b616ccd886d9c2d6ce2365cce705ad738235b705adb11af22d74416ccb94e968d965b32d0d996cc9cc6cd362d9960d69ccb51b5b82d6b7086b4d6e1723745ae9026cec5b48dac0d5a9cc6cb561ad4d8e96a1cd5a3716b90d69ad05ab535a356a6c35a9b1ad4d839ad1ad365c86d35a369ad026b9636c1ada2d963a97648d5a9ad0dc5ae46b2d91acd5a42d5ac9b1b62e51ad3356a1ad3968d96b435a6b46ad604dca740
  decide +kernel

theorem part_lrrlllrrllrllr : start.l.r.r.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrlllrrllrllrl part_lrrlllrrllrllrr

theorem part_lrrlllrrllrll : start.l.r.r.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrlllrrllrlll part_lrrlllrrllrllr

theorem part_lrrlllrrllrlr : start.l.r.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a371a5cb88d59b3348e7492d69ad1cae539721ab94d68d996ce26d381b4dab50d6a6ad6413966a6b35a0d9b1a66cd8d9a31b32d93366c6c6b4d861b2d336986b62e966b4496cd8dc2d9b1b84d6b1b60db1b1ab619b3635a30d5b316ccd9a274e1ad98cd6cd860e5729b398b6c473634d6d8e0b671ae9d046b32d724d999b64609ad4ba5399b62e40d9966b2c6ad474d6896c6b4b3a636359aa4b83747196b26b6535ce36c344ea6e523c92e71c912
  decide +kernel

theorem part_lrrlllrrllrl : start.l.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrlllrrllrll part_lrrlllrrllrlr

theorem part_lrrlllrrllrr : start.l.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7332d9b86c4e72e46e469736b0da6d6839b8235a6b2da4371996b4d5a368e49ad90daa6d44b6c6c5b6389b58d9cba0e6d82d9b6873611ad39b16c86e39b60e62dc73686d84dac72da1cd68d96b41cd637416d369ad0da6b46b4d6836c6cdad023969ae62db106cd996ca35cad0d573370c9ab671904
  decide +kernel

theorem part_lrrlllrrllr : start.l.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrlllrrllrl part_lrrlllrrllrr

theorem part_lrrlllrrll : start.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrlllrrlll part_lrrlllrrllr

theorem part_lrrlllrrlrl : start.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4b653569ad1ad2d90cd969ad3365b04d5a35a67296cb649b12d6c6c72d35866cb4d98d726c673231ad34d996b0d5c9ad1ad8b641b1acb5a4d69b1acb68369aad660e1b4ce4d68d69b46c6ad0ce5b49b46c6ccc6ae535b236c35c9b46c18d9b1cc6d3363616cb4d6c35c99b4c72d08e6730d9ac6c732c69b6337131b04d65ab5a626b691ac6cb64ad56a496b33996b0d69ac6cb642da9ad66139ad45ad0d99b1ad8d85ad8d8da5a6b09a6ccd998b6669ad8d984c6d33652d6a908
  decide +kernel

theorem part_lrrlllrrlrrlll : start.l.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrlllrrlrrllrll : start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4e968d9ac36966b1ae62ce961ad4da0d38dc6ba1b361ad68e568d9b06636969b62ba46b39686ce62cda58d99b166b62c3a569ad8ae5069c6b358d9b0e95a6d2b51acd68330
  decide +kernel

theorem part_lrrlllrrlrrllrlr : start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad9b0b8db163666e37059ad98b0d6c6726b662cda4366c6c5b1cd8d8d99b360d986cd8d8b639c6c6cd85b606ccd9b0b8d6d8c6a371c6cd85c6cda62e034db0db16ccd9b06b662e91adb0e5b6606ccd9b1b0ba3b31b30d99b3636c1746b5b18d9836c59cc6b662cda41a74371b1b39c171b369c2c73368d9b0b3666cd8586b662ce963666b36166b62c1b6362d8d9b1b616d8367169ad8d8b6c0d9b1b85c6ccd9c2e1b36362e3671b1701a746b662ba4d6cc574a3a5a6d8b436c6c6cd85c6cd9b1b0c6b36366c2e3666cd8586b662ce98d9b36166d8a0ce0
  decide +kernel

theorem part_lrrlllrrlrrllrl : start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrlllrrlrrllrll part_lrrlllrrlrrllrlr

theorem part_lrrlllrrlrrllrr : start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b68e968e99b835b1726b662b691cb4da5a0d336c65b89acd686b5b0b9693716b6884da5a6b62e46d8e35b41ad98b36c4d9b4d859b628db169b358ba41b319b6335c36730e969d2b46ba3583235a6b46b3586b2d64d96c85ad636365b26b5826cb5935a6b435a5b4b49b2d642d66b1b51b2d9365b210
  decide +kernel

theorem part_lrrlllrrlrrllr : start.l.r.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrlllrrlrrllrl part_lrrlllrrlrrllrr

theorem part_lrrlllrrlrrll : start.l.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrlllrrlrrlll part_lrrlllrrlrrllr

theorem part_lrrlllrrlrrlrl : start.l.r.r.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrlllrrlrrlrrl : start.l.r.r.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ae5635a9c3956ccb1cad9938366c6d4e9d034d9c59b3366c346ce2cd9b1b16c1ad8b3b1a366c59ae62e06b4e5935a72b43566ccc9cad36716c0639c6b366c0da71d386ae538d5ca741b3639d1b0726ccb36c6c5b0e569b4e2d836c6c5b1cce70b86d8d8b4d9a6d170369ab46d686ad3665b23569b32d9031ce359ad80d95b2c6ce2d9b1386ad36972706b5635a9c369ad46d81a74b34d6c59cb0d672d0d659ad931b32cd6c5c1acd96356a0c6d366b06ccb66c4db0d996d8d89b60d9b16d26c73362d9b137035a9d1ad4e86ad99368e56cc9b6036635cc59b4b1b336c2e35b3161cad35b167286ccb6366c5c3665a6cd8b6835b166d2c6cd8b35b16068db1b3580
  decide +kernel

theorem part_lrrlllrrlrrlrrr : start.l.r.r.l.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8ad9b18d6c5b627435a5b26cd8cd6c60d9c56cd8b1b38b66c4e1b62b696366c5ad89d0366c35b1726cda633691ae8da5a1ad8b3b16366ce166b98b0db19c9ad8b36906cc39b60d99b616b626d86cd8d8b66c6d84e86b62e9370e66cd866d989b81b32d9c4e395b389c366c5b3626d86d8d8b66c6c4ec06cd86b662cd6c6356cd859d8b0d6c5c9b36633690d9b1b616c6cd9c2e1b36362cd99b361706b662ce963666cd859ad8b03670736c0e5a6b62e46cd61cad935b1749c35a6d2d06cd1ccd70da35a6d2d1b3583646e1b3633693666d361ad86c3969ad8b90d6c5d26e1b336c2d6cc4db06b63638d6cc5d26c0dc6c35d1b4b46cd61b62d35b166d2359b4b41b360dc0
  decide +kernel

theorem part_lrrlllrrlrrlrr : start.l.r.r.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrlllrrlrrlrrl part_lrrlllrrlrrlrrr

theorem part_lrrlllrrlrrlr : start.l.r.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrlllrrlrrlrl part_lrrlllrrlrrlrr

theorem part_lrrlllrrlrrl : start.l.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrlllrrlrrll part_lrrlllrrlrrlr

theorem part_lrrlllrrlrrrl : start.l.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4b4d5b62365a35a6b4d16c8cd69d2d1ac6d35b0dd0b5a18d6d85ad26b4d721b4b4b5b1724d6b45ad219d2d35a359ac359b361b616b5b309b4cb710c35a5ad25b2d358d9b16b426ad4b599b2d344359b531ad366c1ad86acda6899d2db1363a5b5235c9ad0d9a5b3626c6b6634e5b361c1ad2cda5831b3a1b2d34da6d83637259b4c4d4d726b635b074ce741b66335acc58ec99d98c35a66c19c1ad3635692cd99b2582
  decide +kernel

theorem part_lrrlllrrlrrrr : start.l.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d9b83696d26c35335a71adb306cc6b4d68d61a6365b26d2d91ada365a1cae536c56d28d6a72b641b361c72db30da5a3a66d98e836c66d31ad8b35b1872d369720d98e0d9b19b25ad8d98da5b26b0c69b2d3365366c5ad1cb62d90d0d6b4c6d1c972d698da5ad30db1b509ac6b93359b2c3568daa4cd96c99b2da4d86b64cd72686ccd5a9b0d566b2c18d6706ad4d8d92cd5a6c6ad4960c
  decide +kernel

theorem part_lrrlllrrlrrr : start.l.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrlllrrlrrrl part_lrrlllrrlrrrr

theorem part_lrrlllrrlrr : start.l.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrlllrrlrrl part_lrrlllrrlrrr

theorem part_lrrlllrrlr : start.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrlllrrlrl part_lrrlllrrlrr

theorem part_lrrlllrrl : start.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrlllrrll part_lrrlllrrlr

theorem part_lrrlllrrrll : start.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6dd0cdc6d86c35b36639d0d0cda9a9b2b6944f5156ccd8ae9948
  decide +kernel

theorem part_lrrlllrrrlrllll : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b2d9b874dac1cc39666d31b363633666cd8721ccec68d69cce581ad35728d5b2835a738e35c1b36399b1b39c06cd8d69ae606ad4d999b4cc356b3037465b634d65c35b630d9b1b1b2cd8d836cd8d86cd86cce71ce06d3357326d435b36360365a9ad663a1d935b360366c69a6cdb0e6c391b33939c7381b370b64d4d9ce1b31cd8e6c1b30d9b19b49b636369b501b2e4d39723b269ad900
  decide +kernel

theorem part_lrrlllrrrlrlllrlll : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad9b60d99b360e5c8e71cd86ce703b331ad9b1b306b64d6c8db43674e83a6b646e1b39c036cd8d1ad9b06ce3661ce366c367381d3cc8d726b1d35b21adb1b606b64d58e9ad0d6d8db00366c7361b3639c1b1b8d6c35b26b60dc6ba1b4da0e5a1b8da39b0da6d4733a51b3635ca06e36c366e0d9b86cd83968d9b1b1b8d9b06b63670d71b3b01b38dc7039c6ad1ce35a1b535b236c59ad93836a6d1caea600
  decide +kernel

theorem part_lrrlllrrrlrlllrllr : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b66c6c35b366c0d99b30e71b361ce39c0ea76661ad36c359cc3a6d86b4db035b26ae474d687336c6d803b31b26ce61b66c6c366366d8db01ad8d8d96c6ce0d66cc6cd8b65a1cb66c6d80371b1b386cdc366e06b46ce70d8d71b0d761b39c1ad8d9d03666cc1ce358e71b435aa6d4738e91b536a3a66d4c06cd8d8d98d936666e361ccc36c71ac6cd5a368e99b00
  decide +kernel

theorem part_lrrlllrrrlrlllrll : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrlllrrrlrlllrlll part_lrrlllrrrlrlllrllr

theorem part_lrrlllrrrlrlllrlr : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ba32f4cec70d868
  decide +kernel

theorem part_lrrlllrrrlrlllrl : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrlllrrrlrlllrll part_lrrlllrrrlrlllrlr

theorem part_lrrlllrrrlrlllrr : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6bd1d6c1d36cc1d30dd199e35c72e0eb6c365b40f4763874ecc039c6c72e1a6b66c3666b60d686d35b0d68e9d986ccd981b33a2e71a6cdc18d696ccd8c1b366c6e0d9ad36c0d6733986d606b8d70cd9b1b46b6361b0e66c6cce1b1ad9b0d6b60e5c839c5b38d9c26d3a336c6e1b637060d6cd86cdb1b06cd68d69b2d900
  decide +kernel

theorem part_lrrlllrrrlrlllr : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrlllrrrlrlllrl part_lrrlllrrrlrlllrr

theorem part_lrrlllrrrlrlll : start.l.r.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrlllrrrlrllll part_lrrlllrrrlrlllr

theorem part_lrrlllrrrlrllr : start.l.r.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd6c366c70d6cd873366c0dcc6b67074ec83a7986c6d8d878dc71b1b38d81ba6369b0d9b1ccd1b35c36c0366c71d3386ce35b0d9b1ad07335b0d9c6b436cd86b66c0798db0d8dd1ad0dc6c738db0d9b80e99e631b6361cce9c8d9cc6d803b2759a199b6366c3599ac366d86cb3660d9c69ad8d9ce06cd8d98d5a6d80d96d8d9b06cd8d359b60766c68ecd8d806b6c6c365b36c0ea76660e7646366c6cb46b61d98e4db06e6366c359c6b4359b361b2e359c06d8d98d99b0d9b1b33660d5b63661acb59b6003c5733635b1c36cc72d9b03a61e4ecc38cd9b1b1b358d86ccd9b0d731d06b5c365ac3b276601ea766464f6c68d5b360e764340
  decide +kernel

theorem part_lrrlllrrrlrll : start.l.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrlllrrrlrlll part_lrrlllrrrlrllr

theorem part_lrrlllrrrlrlr : start.l.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73b0dd0cd666ccd135b31ad9c1e4db3073a31cba6369b0d9b1acd1b358db035a6c6e335c0372d93b227a2b669b361b363635a6c1ad9b86c3596ce6366c072d9b1c3b3203ac98d74e89b333358dc6731a6b343566b435a9b4474cb96cd8e1b31b336c707664db1b586b61cdb0dc072b4d946cab53715a72884
  decide +kernel

theorem part_lrrlllrrrlrl : start.l.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrlllrrrlrll part_lrrlllrrrlrlr

theorem part_lrrlllrrrlrrl : start.l.r.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6f47b3074ec1c35b36361b370dc1b3366e1b60db1cd86e06cd68d9ad0d5b29ad690dad1b586d4dac81e3336783a6d86e86c7a3360e66d8da1b366c1ad365a359b36366c035b639d0f186b5368dc9b0dc6d35a81b36c6c366d360d5a6ad46b4d5a01b38d3666c35b1b1b63835c6ce1cccdc1ae636c36b46d80da6b61d3b0731b36366c738359ac1b336635b1b360e9b61ba0dd19b86cdb1b606cd8d9b1ce00736c39c3c70d939d1b6c1b3706cc3a746e1ccf06b939723741cd8d1cd8ea7660e6c74d0eb1b4b91b639cc0e6c6c0ea746b1ce3686cae7198d6972e4c366b1cc6b530d5b29aad691b634d6c980d9b1c6e31b38c6e98cdc6e86c369b9473686c1d38e35356ccc6ada661ad359b306b598e36a00
  decide +kernel

theorem part_lrrlllrrrlrrr : start.l.r.r.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7a64d9c6ca6d8e391b66e18db1b86c36c6d86d5a3681b36366b60d8d6761366c6cd8d986d363a6d81ce8cd8d9ad360e5a6cd806cd8ce64e65b3621b638d353968d9c66e26b53a31ad4e3908
  decide +kernel

theorem part_lrrlllrrrlrr : start.l.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrlllrrrlrrl part_lrrlllrrrlrrr

theorem part_lrrlllrrrlr : start.l.r.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrlllrrrlrl part_lrrlllrrrlrr

theorem part_lrrlllrrrl : start.l.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrlllrrrll part_lrrlllrrrlr

theorem part_lrrlllrrrr : start.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7a6b99b861ba8638d5adb63870e85cb6c7438d99b1b3661d38d9b6039763a35b31b660dd30399ad986ce9c1d3399d072cdb60e966d6c0d9cc6cdc074cd6cc7438d9b1c72d9b07338d6c6c1b663a35b1c6b67003b9271b2d746ccd86e983ba6301dd15adb31d1cb71b0ecc1ba43860e8
  decide +kernel

theorem part_lrrlllrrr : start.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrlllrrrl part_lrrlllrrrr

theorem part_lrrlllrr : start.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrlllrrl part_lrrlllrrr

theorem part_lrrlllr : start.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r (by decide +kernel) part_lrrlllrl part_lrrlllrr

theorem part_lrrlll : start.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l (by decide +kernel) part_lrrllll part_lrrlllr

theorem part_lrrllrl : start.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d4d35a4d6355a9b362b66c51aad4dd1b15b36286ad4d9b15ad28d5a6cd8ae6506ad568d5b8ad90d5ab475680d9b2b64674ab59b3985355d4a36a57529ab50d762a7a547634d9a2b5a941b35335a9a9acc754e8d5a039696b26d8ae5395c8db16c96ab506b2ce5a6b46d2d3581aad4d56a8cd66ad1835673a8e70d9b06acd6cc346d59ac8e3a66c0
  decide +kernel

theorem part_lrrllrrll : start.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd66b1b435ac356b1b51d2d3568d66b06cd60d9b19ccda9c35b035b1c5ad8e89ad39686ccd96c366cd8d0d66cad1b36682d6a745ad8e886ad4d3b1976326ad41b358e8b696d13a65ac8d9b2c5b3586b365a2d9ac16cd6368dac5b608d5a9b1d8cbb19356a06d4d8d9b1635aa359ac6d1d32d64d66b06cd980
  decide +kernel

theorem part_lrrllrrlrll : start.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4b4b66c5b4935a5b48d65b2cd9689ab5b2c45ad235a6ad1d31ada4da2d643699ad4e16cd89acd68dac366c5ad90b666b53845ad2d92e66d316cd891ad936366c5b50b666b531366b16ad91acd68b66c45ad9368d9b16b508b66c5b49b58cdb170b673111b4b4b66c5a4d5a72b50d6c5d2733658b5b116b4b5a5a40
  decide +kernel

theorem part_lrrllrrlrlrll : start.l.r.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b335ac6c2d99ad0d6b1b1acd68d6b05b3662359ad1ad86cd98b66b035a6b46b3586b2d64d69ad05b4cd66b46b5826cb59359ad0d66d2d16cb590b56b1b1b2d9359ac11b4cd66b46d0b5b31359ac6d1ad35a359ac16cda620c
  decide +kernel
