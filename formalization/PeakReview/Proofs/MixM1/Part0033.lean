module

public import PeakReview.Proofs.MixM1.Part0032

/-! Mixed root 1, leaves 647486 through 667088 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrllllr : start.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x738e70d9b86cdc1acd68367386b4d68738e70d9cc6ce610e6738738e639c738366c1d8d69ad0d9ce1b36399b0839c6e1b63b0d69b0738dc369b0dc6c6cd8d6c21ce39c39c738738e706b35a0e9c7386b4d68738e70e6731cce6103b1c6d8e6d9b10d9cd81db63b06d1b9c3c71ad358da6b41ba3760d6c41e70db3837272d9ad1b35a0ec761b3600dcf381dc1b636c39a9d6c4d61cd3b3626a01b6e1e0f2f2372769b439c6cd80e6db1d0dacd807790e3b1dc87339a8d9ce5401b36366c35b1b360b669b26cd3644d96c9b2d919b3628d9b1b361b4d8da6c16ad4d5a89b2d9365b23366c50d9b361b366c16cd364d69b226cb64d96c8cd9b146cd8db89b0d9b1b64d82d96a6cb644d96c9b2d919b36280
  decide +kernel

theorem part_llrrllll : start.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.l.l.l (by decide +kernel) part_llrrlllll part_llrrllllr

theorem part_llrrlllr : start.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e3636cd8366c6cd86cd8e50e71ce1ce35a6d06cdc369b0e71b86b636c20d9b1b46ce34d9b11b3636cd8366c6ce1b363a7103a716b63689cb67135c9b3446d6c6d839c72d936720d69ad16cd8b072b69c4e59ad3688db1d16cda35b09d38d9b135c9ae440f61e71ce0739c78f01ecd83d9b03d9b1ad81eb4d6806cda36c2e6c6e135b1b172a369b46d35a16cd8d9b0c6b358d9ac2d9b14366c5b36272b46cd8dc2dc6c4db1b16a81ba766c61d36c83671b4e1a6a6ce369b42d9b151b2cd9c7325a80
  decide +kernel

theorem part_llrrlll : start.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.l.l (by decide +kernel) part_llrrllll part_llrrlllr

theorem part_llrrllrll : start.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d7631ad8b59ad11b63a5b35886b62e66cd86366c6cd85b3628e96b98c6cd9a2d9b140de8c75a6b436d0dad8d86dce20d9b159a6b62b346cd8acd366c56680
  decide +kernel

theorem part_llrrllrlr : start.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce6366c6ce61b360eb3586d9b1b3610d9b1b36366c31d9b0eccd9b0839c7386ce636738366c1b5a6b435cc6cd8e66c21b36399b1ccd86b60db35874d9b1b36103b8d9b0de707674360733b1c6cda367340763c3b1d87339639c73c3340d9b1b361b4d9b0e6731ab5a01d9e9c361b9c79c0396d8db0dc6d80d7760ee703e3686c6e3c34ed1876cda0d8ec7706b58da1d9b43406cd8d9ce0d9b1b61cd8e68e69d36006cd366366c6cd0b59a6b3513969cb916b628d66c6ccd85b3589ad35a2d4366c6cd86cd8d9b05ad353669a89b2d9365b23366c51b34d6366c6cc2d5a6ad135a6cb466b6280
  decide +kernel

theorem part_llrrllrl : start.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.l.r.l (by decide +kernel) part_llrrllrll part_llrrllrlr

theorem part_llrrllrr : start.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3a3a74396b4d6836b4d686cd8d9b1b610e71d386b636c366b06d69ad0e9b36366c20e747386d69b41b635a6d0d9b1b63a21d3a3a7436c6d1ad35a0ec6b4d686ce70d9b1b3610396d9b1ad81d9b61b36c0f3872d9b46cd806db47836c761cb66d1b3601b358d9b0b66c4d9b158d9b1acd85b36274ac366c6b616b4d689b362b1acd6366b0b66b44d9b1580edcc3d06b62d99b3618d9a6cd85ad35a23a5b36631b366c2d69ad10e66cda16cd8e6c31b36366b0b66c51b366c2d9b1b3618d9b1acd616cd8a06e9766c35cc0e71766c46adc6c46cd8accd9b1598d9b1599b362b300
  decide +kernel

theorem part_llrrllr : start.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.l.r (by decide +kernel) part_llrrllrl part_llrrllrr

theorem part_llrrll : start.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.l (by decide +kernel) part_llrrlll part_llrrllr

theorem part_llrrlrllll : start.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdce1b434e66d8da1a35d3a1b46cd8d6c363ac761b05ad8da366c6cd82366d36173369b09b4d8ec761b1ccec740b69b46cd8d9b043a71b9c36d8db01d38db1b606e370d8ec761b36366c0d9cc74cf3870366c763b0d86cd68d9ce33406b4da369b0c6d368e674d8d8d9b072d9b4da1ad80da6c6b636c0d6d361d86c763b0d9b1ad81cd9c3939b38723a5a763670ec41b363a746c36e1b362d1b397620366c6cd860
  decide +kernel

theorem part_llrrlrlllrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b35a0d9b1ad86cb64366c6cd86ad91ad9b0d5a8366c6b61b358d9b06b4da366c6cd81b36366c3596cd8366c6b61b2d9035b1b363c71b06b4d6359b06b635a6cd8366c1b35b0d5b31ad4366b61b4d81b6368d9ad8735a1cd8db06b669ad83b368369ad61b3680d9b0da6768ec36c783ac761ad8ec04d6b1b34e71b06b4d686b63669ccd820b5b1b46b46d8d68762ec46d3635ad83666c36d1ab46cd681b35b0d9b0d9ad84d9b46cd86cda235ad8dcc16b6c6d09b4d9ac2d9b36104
  decide +kernel

theorem part_llrrlrlllrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7336c6d836736835b1ad86cd6366c1b4d8d9b1b36035b4da1d986d36366c6cd8359ad8da035b1ad61ae91b636c35a1ccd731ae6d1b60366c366d378e061b358d9ac359ad1ad3b16835b1ad86b66b40d69d8b46b4d68770f0da69b36366c1b35b1ad80bb4da1d86cd9b1b360d6b635b011b358d9b0d769b43cc16bb31d8202ec761b335b1ad8366da074cd6d361d981d368d68dc6c3b85d88da6d1ad1ccda1d98bb104
  decide +kernel

theorem part_llrrlrlllrll : start.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrlrlllrlll part_llrrlrlllrllr

theorem part_llrrlrlllrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b63b0da6d86b6366c1b368da6b6039b86d86b635d8ec0d9b1b360db1b46b635b00da6d1b635b06e361b4d1b4db0d6c6b60e71b636c0d9b1b3586b646cd8d9b0d680da70e66e366d0d9b681ccda6c6d8db06cda6d01b3636c36366da1cd86d341b2366c6cd86d9b06cd8d9b0da1b66346cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361ad1b36366c3681ce4e68ec6d3876390e6d1b366c36c1b3636c706d8d6cc6d0db1b4e016b4d68d9b1ad86b46b6368da1cce43669ce4e47636c70f1c8f1b4e1d8e408
  decide +kernel

theorem part_llrrlrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrlrlllrll part_llrrlrlllrlr

theorem part_llrrlrlllrr : start.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b6cc760d74c367386d86d8d68d6cd8369b1b41b39b43b0da6c6cd8d6c1b335b1b402dd31b47638d9a6c6cd83b1c6cd8d6c04d66b63686cda6c1b36366c6b60d9a6c1ad9a3b0d66b4d86b6681b36366c35a8d66b43c5e235b1ad1b2d1ad3635a1ad9b0d5a8d9ad016b636c366c6cd83b1d1d8ec0e5a72e46b397208da6c6b69b0ecc3666b635a1b360ec746b668eb016d363b1d1ad8ec1ae9d02763a3ac7435a369b1ad1b35a1d62eb11b35b0d6c359ad1ad602d74c6b46ce968db1d86c10
  decide +kernel

theorem part_llrrlrlllr : start.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrlrlllrl part_llrrlrlllrr

theorem part_llrrlrlll : start.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrrlrllll part_llrrlrlllr

theorem part_llrrlrllr : start.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72e4d68d69b4366d36866ce70c3969cb91ad35a1b376386d0b5b4d84369b1b361bb1c36d8e0ec6d60bb1d8763b046b4da369b0d7370db06b5d3a1d81ab6d86b46cd83666d8db0d68db46b405b98dcc3b1b5820d9b1b361ad8d35b1ad3606cd8d9b0ec6c7635a6b01b36366c3a74763b05d3a39d0d0d9b1b361d3a3b1d833a71d8ec1b300
  decide +kernel

theorem part_llrrlrll : start.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrlll part_llrrlrllr

theorem part_llrrlrlrl : start.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e370db36366c6cd81b66c6cd8d9b01cd9b1b8dc371b80e6cd8dc6c6e37600371c6c6d8e366c6cd81b36366c16cd8e66c35a6cd826cd8d9b0d66cd82d66cd1ad611b638d9b46c6cd836c786d3636366c0d9ac6cd8d9b0d682e66c73366c6b606cd8d9ac135a6b1b35a366d0e5a1acd639b16e2732d05b36366c3669ab36086cd366c35ac2d6b1c4d6b1c5ca366c6b4e65a1b36366c16cd8d9b0d9ad09b3639969ab0d5b342d66cd1b440ed86d9b3606e70db366c06d9b1cd9b03766c6b6039ce36c366c6cd81cd9b1b361d8ec01b35a36c2d9b136b1c5ca35b1b361ad35a16cd8db09acd635ac2da6c43665ca69b36362d9c4da717280
  decide +kernel

theorem part_llrrlrlrr : start.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d36366c367385b36235a6d1b4d86ce743366c4366c6cd8763ce0ec760ba74763b046cd8d9b0f6386ec70763b05d3a3b1d820d9b1b361b362d9b11b36366c366c69b363981b36366c3a7473a16cd88d9b1b361d3a3a760b9d1b840
  decide +kernel

theorem part_llrrlrlr : start.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.r (by decide +kernel) part_llrrlrlrl part_llrrlrlrr

theorem part_llrrlrl : start.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrll part_llrrlrlr

theorem part_llrrlrrl : start.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361ad0d9b1b361acd6366c1b36366c35a0d9b1b361b36366c1b36366c366c6cd81b363668d9b1b360d9b1b361b36366c035a6b46b4d68762ec46b66c35a35a6b435b361ad1ad35a0366c6cd86b46cd8d9b0d8d9b0d9b1b361ad1b3581b36366c36c6d69ad0366c6cd86b603669b31b36366c1b34d98d686ad5a356ad06b34d9a6cc3666c6cd3660ea6d606b369b0b66d361366c763a3b1d0d685b3635a6b4235b361b2d91ad365a86ad365b23569b2d901d2ec4d6b16cd9a23666b1ad1acd686b5a356b40d7316cd989b3369b0b66c6b4da11ad8b5b31359b3616ccd9b080
  decide +kernel

theorem part_llrrlrrr : start.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad0d69ad1ad35a0d9ac6cd86b46b4d686b4d6366c35a35a6b40d69ad1ad361d8b91ad35a35a6b436c5d8835a6d1b361b69c36b4da06b4d68d9b0d6d81b36366c369cda60da6c6cd86d9c36b4da00d5a6d2d91ad365b21b2d4d725ad2365a9ad2d906cd8d9b0d96a35a6ad0d5a6cb646ad365a81b4da36c6dc702da6c6d8dcc13673872e706e370d9b1cd8366d86cda1ad36366c05b39c35cc366c73639b0d82366c6b6c760d74c16cd35ce1b426ba635a359ad361b361ad36366c1ad98ec35b46b602d69b46b636c363a746c1074b5b1366cd85b34d9b08e96d89b3668b59b3610d6c5b39c26cd8db1ad82da6c6b635b046b98b66ce1366c6b63685b3635b1ad080
  decide +kernel

theorem part_llrrlrr : start.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r (by decide +kernel) part_llrrlrrl part_llrrlrrr

theorem part_llrrlr : start.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r (by decide +kernel) part_llrrlrl part_llrrlrr

theorem part_llrrl : start.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l (by decide +kernel) part_llrrll part_llrrlr

theorem part_llrrrlllllll : start.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cdac760dd8e835b31b3661b36364d9b1cc86d8d6c366c69b36350374e1b986cd9c35b360d9b1b94da1b34da6d035b1b61acd4d9a0366cd86b66c1ad37269359ad21b6b1d84779c3b06f387603ec70f4e0359ac6b358396b66c36b41cb670766b1b35836cd87c9c1b360eb4d687670ec21bb1d0dd383b4da1d8e3479c3b1c41b360fa70f30761b3586e70dce0ece1d8e89bb1c43c9a6e5372821b5a36c366ca6b50db1d1b54da83ec70f4e07a61ad35a1b98dc8ec729ba6436758e359b0d82763b0d9b0d9b94d86cd9b040dd386e706d3686e4da3a746cd35a1b41b6c744db4e88e5b366c366cd81d38d9b346cd9b01ad35a334374e29b9c51d8e3366cd86b6684e56cd9b0d6b080d9b16cd88
  decide +kernel

theorem part_llrrrllllllr : start.l.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ace9c6ce1cce70366b98dcc0b669ae9c4d7321ad36a6c1366e637306cd685ad36a6d0d69b3608
  decide +kernel

theorem part_llrrrllllll : start.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrrrlllllll part_llrrrllllllr

theorem part_llrrrlllllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab4d5a2d66b44
  decide +kernel

theorem part_llrrrlllllrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ba743738366c374e1b9c1b3666cc360eb61b366c3793609b66cd86d8472f386e7079d0d8793c8f35b41cc0e5b36371ac39b1b8d80d5a9b2d46ad35689b358c1b6c76136d8ec2396e8dca6e50d9cb670d81cb9b1b361b39a06ad5356a8d5a9366b180
  decide +kernel

theorem part_llrrrlllllrlrrll : start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b366c366cd8366c6ec760dce09b34dd386e44366cd86b6686cb7386e44d69b20f93cc1e706d93636637326c6cb94d81cb66cd86d9b0396ccdb3603ccd9c399b381b36ccd86c36e70dce0366c6cd86cd366c076731b39c0d6cd86dce1b06b38d660379c3b06f387606cd9b0d6cd8366c6e70dce0d9a1b363c9e46b03ae637307cc70ec359ad00d669acd07638d99b1b33660db3b06d9c1d6c6d83738761acd60ed36879c3b0d9c06ec70dce0f4e8763a366c1e70ec7106cd80
  decide +kernel

theorem part_llrrrlllllrlrrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36369b0d9a6d360dd386e705ccd9a6b66c0e66ccd60c6e53635acdcc1ad66c183acd686cdacd86c35b9d0dce030f3a1d86e4d8d98db626c6b4d81d38e71b4738d9b03a71ce38e71b40f3398e66ce06d9b0ed8d83669a6cd8d9a0766c6ce60dce1e6c1acd9980db366c35b36072d9b46b66c0799ce1b39c0db9c361b7386e701b363668d9b1b3603b398d9cc1b66c36e70d836666cd36600d9a69d2b34d41d38d99b1b33660db336706e1da6b60ec761ad983ada1d8ec3a06d66e7036b360ed36c1e70f38366733581d9b43b1d86ad601acd680
  decide +kernel

theorem part_llrrrlllllrlrrl : start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrrrlllllrlrrll part_llrrrlllllrlrrlr

theorem part_llrrrlllllrlrrr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6db1b60dd3a0e9d1b3634d9b1b360738d99b3036d8ec1ba741d3a366c6cd86cd8d9b039c6ccd9b3600
  decide +kernel

theorem part_llrrrlllllrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrrrlllllrlrrl part_llrrrlllllrlrrr

theorem part_llrrrlllllrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrrrlllllrlrl part_llrrrlllllrlrr

theorem part_llrrrlllllrl : start.l.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlllllrll part_llrrrlllllrlr

theorem part_llrrrlllllrr : start.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6e6368e71b34d686cda6d035a738da6d8366ce02e71b4e1b474e2d6b46d61395b636c21cce70d730e56d8e89ae9c41366e70d86cdcc6e6066cd8db63a26da710da6c6e71373208
  decide +kernel

theorem part_llrrrlllllr : start.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrrrlllllrl part_llrrrlllllrr

theorem part_llrrrlllll : start.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrrrllllll part_llrrrlllllr

theorem part_llrrrllllr : start.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad3568d9cc6b661b0d66b1b3635b0d9b0366b1e70e39c3ce1e7073826cd8e71ce1ce39c183569ad1ad636c361ad3636c746cd81acd68dcd879c1d386e9d0dce0da7418d9b1e70e39c3cc761ce0d680
  decide +kernel

theorem part_llrrrllll : start.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l (by decide +kernel) part_llrrrlllll part_llrrrllllr

theorem part_llrrrlllrllllll : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrlllllrl : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d74c6d135a6d3683597339c399ce09ad36a4359ac9b3646adc9a4d6b483731b633666c19acd86d8e3666b383b31d0da6c27a63c8d6cd8761b36336986d9b0ecd0d699b3039cce9c36c71b3b00d636b4761acd8763a3670759b0ce9d8c86b939738366c10
  decide +kernel

theorem part_llrrrlllrlllllrrl : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72db361d8396b66c3b36036c6d87361d3363b360d9d81b38d9b0e71b360d9b1d3661b363ac0378ced1c1b633a6c6d8366c66ce36700d66b1acd60d9b1b361b6361b363a36c7075a6b43c668766c7351b343ccd3a90d6cd8d98d9b1a87c2d66b106d8cd9b1b60d99e1ad8cda60eccc767076699b4c381ad0de70ec1bb1d81b366c366cd8366c6cd1b3636835b361ad9b06cd8d9366c6a07a63cc36cd8766c1b3638d9b1b3606d9c3b38366c69b3301ad35873366c366cd836c9b34d0dd8e23e466cd8d3669a1b9730eb473836c31e9d0f0d9b0f271b8dc1b366c1835b361b6686b4cd986d68ec369ac1d666b30d6396b3586db0ec208
  decide +kernel

theorem part_llrrrlllrlllllrrr : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e5b668eb06ec740ee9c37302dcc6d1b366c35b360da6b30dd3886b4dad1d86b361d8e8d9c04ee63687616b4dca6c367339c35cc08
  decide +kernel

theorem part_llrrrlllrlllllrr : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrrrlllrlllllrrl part_llrrrlllrlllllrrr

theorem part_llrrrlllrlllllr : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_llrrrlllrlllllrl part_llrrrlllrlllllrr

theorem part_llrrrlllrlllll : start.l.l.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l.l.l (by decide +kernel) part_llrrrlllrllllll part_llrrrlllrlllllr

theorem part_llrrrlllrllllr : start.l.l.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccd9b0d66d360d9b1ae9d135ca1b3635ca6d0366ce1ad9b06cd364d66d360396b51ec760f4e83cc7986cd8d9b0d9b1b36074e8d9c66cd8c0f27a61e38db1b1b360ec761b36366c366c6cd8035b06e399b3666cd9b036b3581b366cd9b0d9b3606d66b66010d6cd86b6686b4d69b4366d3606d9a3ac366cd86b6681b64da3b361369b4762397638733ac74178cec78366c66ccd9b026b5a2e5b6310e65b3a746b366c35b3606e359b6680d7335b361d0e6758e8082
  decide +kernel

theorem part_llrrrlllrllll : start.l.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrrrlllrlllll part_llrrrlllrllllr

theorem part_llrrrlllrlllrl : start.l.l.r.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6aec53b196b66c3a2366c66ccdc1366b518db1c6ccd6705b3336626b92c3a747638da6d86d83b361d61acd9b0d6cd806e5d33b1c05d8cdad1d0e9c758e8366c66cd86cd86d435a9b63359d83599b35808eccb4d9b16359b28d9ab1b341ad569ad0763366c7360d9b1e1d8ec367603d0d59ab1ab3583b34da361d98ece076666b93660ed9681ae64e9c1b340d9b19b6361b363366c61b3635d8c4d9b1a3697336626cd8d07599a3a8eb4d61a82
  decide +kernel

theorem part_llrrrlllrlllrr : start.l.l.r.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4da36a6d90d9b46cda0d5ca72bb1c46ce65b363b086cd68d9b50369b1b93686d3636c9b41ae64d68e9c6cd9b0d6b606e35b3875a04d69b472bb1c4e99758e880eccd9986b669acd81e8cd6b0d9b6336b61b6c0736339b1cd836666ccd981bb18dc5b3306ad60366c6cd86cd86cd8d9b0db1b06cd8da6b435a6cd8366c6d4d7286cd366d01b336636c99b30ea6b602
  decide +kernel

theorem part_llrrrlllrlllr : start.l.l.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrrrlllrlllrl part_llrrrlllrlllrr

theorem part_llrrrlllrlll : start.l.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_llrrrlllrllll part_llrrrlllrlllr

theorem part_llrrrlllrllr : start.l.l.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d38e9c399ce0d9b1ad35a1ad35a6b41b363731a4d9a6b21ad35366cd835b26cd40d726c6cda6c35b360d66a6b66c0d6cd1b586b4da02ec7474e1d38e706b99d386e60dad0b59d38da70d86b5c9ac136b1d85ad9a36b421ccd35366c9ad1ad9361ad4da35b26d404da6c6b668dac35a6b4369c6d3681acec746d3a1d38e701733935a3a716d63a2732e9d10d69b4e8da9d0d73208
  decide +kernel

theorem part_llrrrlllrll : start.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrrrlllrlll part_llrrrlllrllr

theorem part_llrrrlllrlrllll : start.l.l.r.r.r.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
