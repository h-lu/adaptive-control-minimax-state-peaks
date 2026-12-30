module

public import PeakReview.Proofs.MixM4.Part0088

/-! Mixed root 4, leaves 1748761 through 1768557 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrrrrrrrlllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x75a336cd46399c8db336619b666cc31ccec60d66b366866d359b30c6d6c3373611ad366c6cd833666cc6cd8d9b0636b4d6866d99b30c0ed19b689cb91b666c8cdacd986399d8c1b366b0cd9b3584ec5b6235a6cd366c19b3663669b360c6d9ad0cdb366180
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd9b1b360cd9c6cd8d9b04d6cd8d6c19b3666cc30d66cd8d9b066ccd9b1b360c6cd9b1b360cd9b36366c18366c6cd86d9b06cd8d9b0d86cd9b1b360d69b336681b361b36366c366c6cd8366c6cd86d9b03666cd8d9b06ccd366c6cd80d9b0399b3635a1738d9b1ad09ad9ad83366cd9861b35b1ad0ce66b63684d9b36366c19b366c6cd8306ccd9a363666cd86c366cd9c1b4d9b30366c366c6b61b66c1b3635b0d86ccd9b1b360d669b36366c06cd80
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlllrrl part_lrrrlllllrlrrrrrrrlllrrr

theorem part_lrrrlllllrlrrrrrrrlllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlllrl part_lrrrlllllrlrrrrrrrlllrr

theorem part_lrrrlllllrlrrrrrrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllllrlrrrrrrrllll part_lrrrlllllrlrrrrrrrlllr

theorem part_lrrrlllllrlrrrrrrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x798b7313b317988ec5e6274ba4399ad8d685ce35a6d09b3366c6cd833666cd8d9b046cd6c6d0b99ad3684d6cd8d9b066cd9b1b36083b16d89d62f311d8bb13a5d21b366c2d9b361366738e705ccd66d08d9b3616cd9b09ae71ce0b66b4da103a5d26c6b4d86d99b30cd9b336618ec6758c3b33646766c6cc274ba9072e93635a6c36cd619b366b09d8bb11d99a2ecd3584e9752035b0e974a6b51ab5356a1ccd9b1ad82e66cd8d6c135b36366c16b66c6b08d6cd3615ad69b0a7662ecc505d2e94d6a356a6b0e66d36173369b09ad9b1b0b5b34d846d66c2b6ce14eb1792826b5363566c35b363585ad9b1ac27662ecc47662bb314e974a0b5a9b1b361ad99b0b6b3613ac5d623c95d29ad410
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllrlrrrrrrrlll part_lrrrlllllrlrrrrrrrllr

theorem part_lrrrlllllrlrrrrrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3364d9b1b360e35b26b66c1d83666c99d930d9b1b266cd8d9384d9b1b361b36366c19ad9b0d6cd8386ccd9b0d9a6cd833b34766c186cd8d9b0d9b1b60d9b1b361b36366c0e760d9b1b1b3619b3636366c380d5b26ad9b07474eca398764cd86cd8d938d5b2709ad9b0d5b360e3a9d61b0ecd1d9b066cd8366c6cd86cd8d9b0746b366c359b360e86cd8d8d9b0e356cd8700dd0
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cdc70
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b666c3366cd8d9863b19d68c35b271acd9b1b360c74d98eccd91836669b26ccd98d9b06c74dacd90d86cd36364cdb260db336619b3666cc31d8ceb461b366c6cc3359b36366c18ecd866d99b2306ccd98d9b1b360cd99b31b36366c18d6cd8d9b066cd99b3430d99b31b36366c19b36366366c6cd831acd9b1b360cd69b36366c180
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d98d9b1b0cd9b1b31b36366c18d9b1b363619b3366366c6cd830d999b26ccd8d9b06c6b64d9b36366c0e70366c6c9b3636c1b334d93666cc6cd81b61b36364cd99b1b260d99ac6cd8d9b066cd8d6366c6cd831b36366c6cd833666cc6cd8d9b061b336366c6cd8335b1ac6cd8d9b06366c6cd8d9b066ccd8d9b1b360c1b36366c36cd8366c6cd86c35a6d1b36366c1b3366366c6cd80d9b0d9b1b361b36361b36366c36cd81ad8d68d9b1b360d99b31b36366c06cd80
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlrlrrl part_lrrrlllllrlrrrrrrrlrlrrr

theorem part_lrrrlllllrlrrrrrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlrlrl part_lrrrlllllrlrrrrrrrlrlrr

theorem part_lrrrlllllrlrrrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrrrrrlrll part_lrrrlllllrlrrrrrrrlrlr

theorem part_lrrrlllllrlrrrrrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7598bad3614ec976628d5d29ab50d9b19b26cd8d6366c1b1ad935b36366c0d86cb64aec90cecc5d98a752f251d2b94d5a86b636366c6cd83369b1b36366c13699b36366c19acd366c6cd823666cd8d9a15b3366c6cd0a6b66c6c2d6cd8d8504ea5d629ad46ad4d86cad9336666cd8d84ec99b66c6cc235b257219d2e94d6a356a6c3566cd8d9b05accd9b1b3609d9b1ad0b6cd8d611ad9b1b0ad6cd3614ecc5d98a08
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7666cc336cd8d984ec99d623ac5d9989ad0d99b31b36366c19b36366366c6cd831b3366c6cd8335a6cd8d9b061b334d9b1b0cd99a6cd8d9b0635b3636619ad9b1b343033b33645b66c6cc2752eb11d62ecc4d686ccd98d9b1b360cd99b31b36366c18d9b36366c19acd9b1b360c36669b36366c19b334d9b1b360c6b66c6b60cd6cd8d98418
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b5a6c2d6d3613ad8d866d99b30c3acd866b69b09d98bb3310d9b1ac6cd8d9b066b6358d9b1b360c6b636366c6cd833669b31b36366c186b36366c6c335b1ac6cd8d9b06366c6cd8d866ccd366c6cd830335b385ad9c2771b0cdacd847670b5b384ecc5d6621b4d8d9b1b360cd9b1b36366c135b1b1b36366c19b3358d9b1b360c366c6cd8d9b066cd8d9b1b3609b3366c6cd8336669b36366c1818
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlrrrl part_lrrrlllllrlrrrrrrrlrrrr

theorem part_lrrrlllllrlrrrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlrrl part_lrrrlllllrlrrrrrrrlrrr

theorem part_lrrrlllllrlrrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrrlrl part_lrrrlllllrlrrrrrrrlrr

theorem part_lrrrlllllrlrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrrrrrll part_lrrrlllllrlrrrrrrrlr

theorem part_lrrrlllllrlrrrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9ab436c6b60
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3636636c6d86d636c1b636c3a6d80d6c6cd86c366c6cc6cdb1ad836c6d86d8db01b635b0d837316e62766c2dcc4762db13b317988738db0e71b0d738dc1b359b40d6c399b361ccdb06dc6c35b4d81ad81b62db13ac5b988db16d89d62ec4366c73361ae71b8366cd81b61b370d9b0dce361ad9c0db00e5c9cb91ad39721b636c36b1b98368db1b61b636c1b60738d8e35a72e436c6d86d8db066d8db0db1b60da0762ec4e99d88e9762733a4366cd866cd9b09ae71ce0cd9ad8da186b670cd9b384dce3619ad69b0c0e9749d2ec472e4e5d21b3670d9b836cd86b67036c35ce16ce709ae71b0cd6cd8600
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b4d68366c6cd86b4d68d69ad0366cd8d9b06cd9a6c6e36072e4d68d69ad06cd8d9b0d69ae46b4d680d9b1b35b186b4d68d6a6d41b36366c35a6b46d35a81b36366c359b9c1b360d6c6b61d98f3035a6d1b5366c6cd80d9acd8d9b06b635b0ec7606b4da36a6d00
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrrrlrl part_lrrrlllllrlrrrrrrrrlrr

theorem part_lrrrlllllrlrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrrrrrrll part_lrrrlllllrlrrrrrrrrlr

theorem part_lrrrlllllrlrrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce55a8d59cccad50d6c6d0
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74b6c4da5b623716e30d69b361ad367381b1b4da3839d1ce871cb93a5b621b36366c366cd86cdc0db0db1ad86d98d7381b603cc66e709d98cecc61d2f31399d8c1ccd939c6cd83636c9ad9b1b06c399c99b64c1b98b7384ecc676623cc5b989d98cec4399b3635b0738dad81ad9b1ae0d9b3635b01b361ccd6c6c3399ad8da18d99b36366c19b3366c6cd8300d96cc6b4736326cb64d96c8da6d86d36c1c6cd8e073a3366c35b0d6974c4e9d16cd8738b66c1ad98d9b3833b31b668635c99d300
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b36366c0d69ad1ad35a0d9b1b361ad35a35a6b40e71b1b8d8738d8d9b1b360d9c6d9b01ce36d0e71b0d9b1b38e70738d6c6b406b93668d69b66c36366c06ce66c6c6e360dc6c6cd86cd8e71ce0e71b035c9ad1ad3680d6c66cd8d9b06cdb0d9b606b4da3586cd9b1b360db19b636c0d69ad1ad4da81b3670d9b38359ce3873369b0369b9874f20d9a6cd86cd8d366c6c1b34d9c68366c6cd86b39c738399b3606b9c35b83b31e606d366c6cd8366c69b36366c3636b46c00
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrrrrl part_lrrrlllllrlrrrrrrrrrrr

theorem part_lrrrlllllrlrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrrrl part_lrrrlllllrlrrrrrrrrrr

theorem part_lrrrlllllrlrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrrl part_lrrrlllllrlrrrrrrrrr

theorem part_lrrrlllllrlrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrrl part_lrrrlllllrlrrrrrrrr

theorem part_lrrrlllllrlrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrrl part_lrrrlllllrlrrrrrrr

theorem part_lrrrlllllrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrl part_lrrrlllllrlrrrrrr

theorem part_lrrrlllllrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrl part_lrrrlllllrlrrrrr

theorem part_lrrrlllllrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrl part_lrrrlllllrlrrrr

theorem part_lrrrlllllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrl part_lrrrlllllrlrrr

theorem part_lrrrlllllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrl part_lrrrlllllrlrr

theorem part_lrrrlllllrl : start.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllrll part_lrrrlllllrlr

theorem part_lrrrlllllrrll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7998dd8ec370dc60dd43a4e71d3873874e370d9c1ad98d9b366c0e9d983a9c39b34766c6c6e073a81b2b543cad999b361d1ac38d833657358a6d566e1456d3a2b594a4dacac8
  decide +kernel

theorem part_lrrrlllllrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad9b361c6b1b4e27644e575a3d09b1b366c366cd839c359b26b4d9b073a0e71b3398759cc1cd98ecc0da6cd86d36c1ce1ad4d9b0d9ac6cd83b1d81ce39c730f38e60e9b6c361d8db1b06cd8db0d9b1b00db36c363661b6c761b1b636d83603966cd86ccd9366c6cdc073ad072cd9ac386cd8d9b0d9b1b1b360d95b286db319b00
  decide +kernel

theorem part_lrrrlllllrrlrrlll : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x753ce33710cd3a9b3636366c1d95b3606cac366c7386b361cd9b0e6c39c1b3639a738366c6b8d8371c366c6cd86cd8d9b01cec339366c359ac6cd1b360d9b87636c386cd8d9b06cd8d9a6b436c6cd9b0074ec39c3a78366c73839ce366e0735b06d8ec0e7619a738e61acd8d9b0d59ab0d9b1cd806cd8e70d8d36c6c6c366c6c6c69b4e367039959b29b2b4e50395d98d9b1ac6cd836ce39c61b36366c366c6cd80d9cf06c6cd86cd8d9d8db03671b63b00d9cc74e86e3b3306d336366c1ce39da0d966c7436747380d9b1b1b361cd8d86ccd366c366c6c6cd81b2b6535b280
  decide +kernel

theorem part_lrrrlllllrrlrrllrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ec53b34766c1b36366c366c6cd81d9b1b361b3636c07536c6c6c8eccd86d8db0d9b0366c6c9b36366c06cd8d366c6cd83666cd8369b3686cd336c6c0d9b1b26d8d1b4d9b1a06d9b0db360d9b1b361b3636c0db3636c35b1b603b33646d9b306cd6366c366c6cd81d9b1b361b36366c0366c6b61ad8db06ce31b36c366c36c71b381b36366c366c6cd8366c6cd835b361b366c1b3636c366c6c00
  decide +kernel

theorem part_lrrrlllllrrlrrllrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x73a8b3b34d1cd9ac6c1d4db3606cd34e83b34766c19cea26e366c6cd86cd8db03ad9b0d66d80ecd8d98d9b07366cd86cdb01d9a36cd80366c6cd86cd8d9b06d8d8e586ccd98d9b0d9b31b360d9b1b1b363606cd8d9367386b360db1b1a6e366b60e760395b26ccd9366c1ad35a34da6b473601b36339b1c3358d9b1a6cd8d9b06c366c696c6cd8d935a06cd8d9b0d9b1b360d66c366c6cd86cd8d9b06d8d8d9b0367386b3586cd98d9ac1b638de0dc66e06ccd98d9b0d9b31b360d9ad1b61ad68db00db1c6cc5b1b638db1c2dc706ce636366c6d83371b1e38366c6cd86cd8d9b06b4d600
  decide +kernel

theorem part_lrrrlllllrrlrrllr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllrrlrrllrl part_lrrrlllllrrlrrllrr

theorem part_lrrrlllllrrlrrll : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllrrlrrlll part_lrrrlllllrrlrrllr

theorem part_lrrrlllllrrlrrlrll : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b659b2738cdc4d9b4db06d363681d3b2d06ad593839c59d8ec339d18e71ce36d1b6036c6d86c763b438738ec740f38cd91b9c6738c0dc5c9b334d9b1b0e9d9a0d5a7073a33713a71b6c36c1b34d8d9b1b0eb1b66807653b2d900
  decide +kernel

theorem part_lrrrlllllrrlrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b636c39d0e71b0e6c766c1d8ec0d9d8ec1d3b0dc1b363b360db1d6035b6c36c370eb1d986c1b2cd9b1acd873a1b66c35b60dc036666b6366c3cc6d983b1b61ce81b8cd366b70d6c1b636c3b1e601e746723d3ac3637180db636c363a75861b4e636c6cd83a6cc6d8d9b01cad9ce1b636c360d9a6d3687363b1b340763b0ec746b6359b039c6761ce363b638d9c036c761b668ecd0738cdb0e7471d806e363b36366c0e6c759cc0da6d86e1d8db074e37039c71d9b1c1b363b363981b635b0e743b1b60e9d86e1d8ec0366c6c6cd8d86d9b0db3606b64d66d83a6d981b8d99c3b36336c6c0db31d9a6079c3b0d9b61acd83666c6cd8d86d9b0db36039d1cc76c6c6cd81ce366c70ecd8d8d9b1b000
  decide +kernel

theorem part_lrrrlllllrrlrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce8e3939c6b6c366c1ad366c3a6d980e9d86c6cc763b360e66d9b0d6d803ce8cdc46eb1d9a1b1ce8c0dce26b6c6b61d3b074c1cecb0371b1d99b8e06ceb06d336273a38ecd8c39c731e71b1b36036c6b61b874e61b638e701ce369b60d99a7436744ec761d8e8db346db01b8d8f3360d9d9806d3b30dc366e136666c6d61ac6d3a20
  decide +kernel

theorem part_lrrrlllllrrlrrlrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrrlrrlrlrl part_lrrrlllllrrlrrlrlrr

theorem part_lrrrlllllrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lrrrlllllrrlrrlrll part_lrrrlllllrrlrrlrlr

theorem part_lrrrlllllrrlrrlrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3ad0b71366cd1b361b366c366c1b59b30d6cd981ce339c6366c39c6c738c6cd83b33646d99b300ecd1b59b306758ecb431b3636c366c6e0d9b361b366c0d9b1e36c361b361b366c366c1b666cc35b336600
  decide +kernel

theorem part_lrrrlllllrrlrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce70d99b1b2db03666ce1b3363666c0d99b8c6cd86cd9b0d9b039c6cec6d81b363b0d9b1d681ce39d83719b61b8d8f33406e3364d9ce1b36366c39c0e719b8c6cd9cf00356cd9b06ad366c1ad358d6cc35a6b46b41b8d9b1b3586cd8d9ac06d9b1cec30d95b366c0d69acd986b4d9a1ad3568d9b380f1b3670d66b4366cc6b4d600
  decide +kernel

theorem part_lrrrlllllrrlrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36736c0e671b4e8367386cb6366c740d99a6cd9b06ccd98d9b035b1b361cf07636c3706d8ec3b1d606cec6d836c6b61cec0d9b1d87363ad01adb1b61b1d8ec360e59b39c36c6d86c036ce7186ad9b3606b358d9ad0da6b46d81cd9b1b3586cd8d9ac06e6d86c738c365a6ccd86b4d66c8356cd8ec6d86c1ad399b2366cd9039c74e86cb6c366c7581ce3a743666d86cb6c00
  decide +kernel

theorem part_lrrrlllllrrlrrlrrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrrlrrlrrrl part_lrrrlllllrrlrrlrrrr

theorem part_lrrrlllllrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllrrlrrlrrl part_lrrrlllllrrlrrlrrr

theorem part_lrrrlllllrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrrlrl part_lrrrlllllrrlrrlrr

theorem part_lrrrlllllrrlrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrrlrrll part_lrrrlllllrrlrrlr

theorem part_lrrrlllllrrlrrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce3636364db1b61b1d3b0d8738d83a9b9c66c0e666c9d43b26cd8d91d9b1b21367386d8db0dc1ce39c1b39b1b361ce0d9c6ce06b9c6c738c359b36366d86c0763cc363718ec761ce0db1ad86e1d3b0d8763b0e71ad8d9b00ee3346e761c73a301b6668db39c60d66b1b361b358d9b036cd8d9b0d9b1b36036d3361acd8d6366c1d9b1b1b3600db3364e26e2cd99b31b361b3366366c1d63b3581b8cd366c3ac036666ccd8d6cc361d46c6ce8ad5949b590ea59b53a26cd8d8d9b0d9b0d99b1b346cd8d8d83656ca6ad943566ac46bac6cd8d8d87669b1b06cad946b4d6884
  decide +kernel

theorem part_lrrrlllllrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllrrlrrl part_lrrrlllllrrlrrr

theorem part_lrrrlllllrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrl part_lrrrlllllrrlrr

theorem part_lrrrlllllrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllrrll part_lrrrlllllrrlr

theorem part_lrrrlllllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bb5162f5cc6d0cdccd98e673070e5da6219b5b638d9c3b19b6381d1ae4e36671b361ad8e3667603ad381e67631b4337638db1d0e674c1c0e1ae9dc58660c
  decide +kernel

theorem part_lrrrlllllrr : start.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrrl part_lrrrlllllrrr

theorem part_lrrrlllllr : start.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllrl part_lrrrlllllrr

theorem part_lrrrlllll : start.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllllll part_lrrrlllllr

theorem part_lrrrllllrlllllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrllllllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4dac370b7139b1b168d66d92e474ba3973a3705b71c21b5a359e4b905ce8e9d09ad68d9e4b90e9b5a0b9c43672c733725b41b4dac16e3709b636730e6d0b9c46b71c2d728dc71b4db0e9b6066cb9c6e82366738e7419cad9b846cdad0dc369b1ad8d9b034e6c6c74e36c6d8183966dc70bc91e4ba35b635b0d85ae761b0833a6d86d635ad04e99adc70b7246b9935a8dc71ce39b419cb71b821b3968e66d98ba4173a3a7420
  decide +kernel

theorem part_lrrrllllrllllllrrll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c3a36c6cd873685b8d8366e1b361b36366c1ce3706cd8d9b8366c6cd836ce0366c6c6cd8d9b06b6706cd8d9b0d9b1b360b9c6e06ccd36731b370399e3c0d9b1b31b36366c1b5b00dc71ad866e38b711b38d9c39b46cdb0366366d686e1b39c186cdb0dc35ce0e366d86e16d88d69b46cd86cdb0dc6d81ce361b38d69b0d9b46cda0f203670db1b61d2db10d9b61b85c9b6362d1b36366c399b383c8d9b361b398706cd8d9b0d9ad82dc6c36c6cd873616cd8366c6cc6cd8d9b06dc1b36366c3666cd83681cad935a371b1b3619b336c30dc716d89b38b91b5366b436c3673838e6d46e1b370606cc6b68e5d20
  decide +kernel

theorem part_lrrrllllrllllllrrlr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x72b4d5a371c6c66e38b4371c5b1b8e2d1b36366c366c38d9b61b85b3603699ad8b5a1ad35a3666d8672b640d39b1359a72b4d5a1cad395a39b1b1726e38b41b3698da66ad935a069b88
  decide +kernel

theorem part_lrrrllllrllllllrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllllrllllllrrll part_lrrrllllrllllllrrlr

theorem part_lrrrllllrllllllrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73365b435a6c72e3395a0d6b1b39740b64d9b1b35a6c1b4d6c168d99c66cad1b36366c36730d98d9b1cd861b366c366c38e6c6c5a366c6cd8738d9b06e361b36366c36730e06d2da3671b3705cb6c2396d85ab91cda363673834dc71b36181a6ce709ab4d6366719cb2367169cad1b366c366c33671c60d9b4b91ad38e5b616b8833710
  decide +kernel

theorem part_lrrrllllrllllllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrllllllrrl part_lrrrllllrllllllrrr

theorem part_lrrrllllrllllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrllllllrl part_lrrrllllrllllllrr

theorem part_lrrrllllrllllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllllrlllllll part_lrrrllllrllllllr

theorem part_lrrrllllrlllllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrlllllrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ace97239d2398b99a4dad1b3968736a16cdc23c78696dc709b66b0db0f1c2db61b5b078ed811ae71c68b66cd86d878f0472e719396a86cd9a7360dad0d6c9b41b1e4b93c7687385cf0dc236e385b6626d6c36b60f1db02f46db073c10d69b32e51cb4e7196e38835ad1b366c6e06b5a359b2d0343a6d49bc91b535ac474e85b33626b99c68b6c6e1b61da3c135b398db05b670d9b383ce1b6702365ce38e6173636c369b60db478343a5ce3c349d2e5436b346d9b06d686b64da0d60
  decide +kernel
