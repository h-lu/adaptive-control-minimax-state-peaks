module

public import PeakReview.Proofs.MixM4.Part0027

/-! Mixed root 4, leaves 548880 through 568431 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlllllrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1accd6356a6b472d34356c6ab5435b346d5a0d9a6d33661ad3666b075360da5c9ad172b94e5a1ad3599ac3359b2d44db16c8b59acd866d689cb911acd36c5a738c3709ad3358d5a9ad1cb5360d66c6ab66846d8b539a369c9b0d66cb516d629b62d46b368b6536720d5a6b1ad34738cae56a6b40d669cd33661ad3599ac03569ab51cad4dc59cb033569b5a2d1cad4d65b1aad69a1c6d688736b41369c6c5cb4d61ad3596b0d66ad4369c35a35a6ccd85b5a26d2e416b353569cb4388
  decide +kernel

theorem part_llrlrrrlllllrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d636ad0cb669ab3584d666b1b2d4d68e5a68758eb486d68dd03d1ab5a1e8f456cb641d3a16b4e58d69ab90e709b62b53696a366c5ca6cd0d69b3619a762d916ad668cb5b345366b1728373ad06369a6b1b62d4e68d9c9b0758eb480d5a9cb3586ab54db5859b8b03364d6ad1a731b4e386b3635a6b42e4d6cd1a3669ad335874ec874d81ad35a35a6ad066c8
  decide +kernel

theorem part_llrlrrrlllllrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrrl part_llrlrrrlllllrlrrrr

theorem part_llrlrrrlllllrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrlllllrlrrl part_llrlrrrlllllrlrrr

theorem part_llrlrrrlllllrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlllllrlrl part_llrlrrrlllllrlrr

theorem part_llrlrrrlllllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlllllrll part_llrlrrrlllllrlr

theorem part_llrlrrrlllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d5a8f643ac782
  decide +kernel

theorem part_llrlrrrlllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d68d6b50
  decide +kernel

theorem part_llrlrrrlllllrrrrllll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b32d9935c6c6cb53568c6d1ab935a6d835a6b46b4d5a863683665b326b355ce0e6359b1ab53658d696ac346d0369ab51ad4d5aa0c
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad635b0
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad2d59ab435a5b4d88b7135a96ad35686b358b59ac45b88d5a6ad1acd561acd5a366ad05b639b09ab4d5a36566cac395a6cad1b2b4d95a0b6c6cd843669b465b29b36359ac366c6cd60cb9b146cb66c362db46c4d966cb16ad365686b64d8b659866b5a356a20
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b5a9cad1b4d996a874e366b40d6a9acd66b0d9acd60359b34d369a636356c91cad4e9728d69b16cd8a6b6935a369b443a71cad53a5b3881b3358e996d936319b36364cd91d8ccd956a0d9acc6b580ecd8cd9b1b38366ccd9b0359cce46b6cc07b358d6c07a70d39ce1b588f266db0d8d0d9b31d33b260d66b4d62d363569691b36635b00
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x79c33726d88f319b6c3634366b1d33cc60d9b2d69b44da3366b2b50d69699b3680d6c9b1cce19b36336c63689ad3568e59ac3672c5ad35a0d65a9b32d911b35a3670d9b1b360d66b13699ad63a1b33636696cc0739c36b135b26c73361c9b38cdb18d688db361b1a6cd68d6c366c6b60d66b106b4d9a6d839ad60e6c5cd88b5a65acd98a6b58adac50db361b666ccc1b363369ad4619b35a63599b36988c0
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd9b1b26c6cd26c6cad3552369b469d38d1ab535a39c5356b26b646ce21d38d39635a6b1a9ad35a39c40d99ac6cad9b14d69ad168d699ad2d0e9d0366b631b6706cd8d86b4d635a6b06cd8d9b0d9b1b0e706d8ce58e5cc39c69ad91accd6c70396c9ad98359a6cc6b35a366c1b06cb64d68e5b16cd1b4cda70ce4356c9c6cce66c6c381b671ce0d9b3663670d9b1b60365ac9ad1b361b8b99cc6cdc18d6cd8c369ad903b19c9b4cd636686ce6336635a6b01d3a34d365b349b2d646d3626d8da3a740e5a69ab64d6c8d9c4d9c74e01b362e93738783996cd89e637380e56ca7362ce9ad161b8ae714d9b169ad9365b22d036c6d80
  decide +kernel

theorem part_llrlrrrlllllrrrrlllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrlllrrrrl part_llrlrrrlllllrrrrlllrrrrr

theorem part_llrlrrrlllllrrrrlllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrlllrrrl part_llrlrrrlllllrrrrlllrrrr

theorem part_llrlrrrlllllrrrrlllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrlllrrl part_llrlrrrlllllrrrrlllrrr

theorem part_llrlrrrlllllrrrrlllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlllllrrrrlllrl part_llrlrrrlllllrrrrlllrr

theorem part_llrlrrrlllllrrrrlll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlllllrrrrllll part_llrlrrrlllllrrrrlllr

theorem part_llrlrrrlllllrrrrllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7b34d9b0d9b36037d1c0dad3a71a369ad358d435a72c6cd9b1a06b355a9d63b00f8e3987a6c730766c66cd8e706cd99b3606b397235acd980f4d9b0ec7600f3a361da1da6b46cd8738d9b03ad8d681eb0eccd8e3660f663b63600d9b169ab5356a2d91b34da2d9366b1b361b66c16e37086b4d68da69b63616b6688366cd86cd83a5b326cb59b1b07a4e5da6c21ba3741ce0
  decide +kernel

theorem part_llrlrrrlllllrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlllllrrrrlll part_llrlrrrlllllrrrrllr

theorem part_llrlrrrlllllrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a34e718
  decide +kernel

theorem part_llrlrrrlllllrrrrlrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrlllllrrrrlrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738ab9e1539ad1b35a15a9ad35a366b42b50e655e38a9b3398ad4d9b1b3615ca0
  decide +kernel

theorem part_llrlrrrlllllrrrrlrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x79723c8eae5475a43ab4760b6a75686e715ce323ce2b9c506d58ec1373871b8c6cd334d6cd86d871a369b1b26c6b4d48d65b3631ad1b2d34d641ab4d5a738b4366ad395a0793a3a9d0e9d06ce3670cf2636b4e3587ab035c6c71b3631b59b0dace35a60366c73619a6d8d8cd1b3635a399b43639b1366c6ccd61b36366b41b86e36b421b638b4d9c5a366c69b3626cd9b0db0e6366b46cd840d5a6d362d369d1a1b395a74b40ea7968756a3ab50763a03a71d4e85e5a3ad0ead51d6a09d94ea2ec711cb35696c8d9ad4d6a1b39835a764ea0f1b1c6e31b2d367168d9b19b3630d69ad1ab506cd6a6b50d9cc1d93c8ed2750eb1d600
  decide +kernel

theorem part_llrlrrrlllllrrrrlrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrlrrlrl part_llrlrrrlllllrrrrlrrlrr

theorem part_llrlrrrlllllrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrlrrll part_llrlrrrlllllrrrrlrrlr

theorem part_llrlrrrlllllrrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1bb1c62e99d31d93b213b2e6b435b681e7186ad94d66b1ccad399586ccd5a6ac0d9e4e80d972cbb31d11d9d86e0eb0ecce6c35b607c7180d572a6acd66c5686b55359b2b40d8
  decide +kernel

theorem part_llrlrrrlllllrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrlrrl part_llrlrrrlllllrrrrlrrr

theorem part_llrlrrrlllllrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrlrl part_llrlrrrlllllrrrrlrr

theorem part_llrlrrrlllllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrll part_llrlrrrlllllrrrrlr

theorem part_llrlrrrlllllrrrrrlll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d2e5356b391cda1b1ad8d56b308d996ca6b4e635a6d836b46b4d684da3566b4d91b86740e6d682
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cdad0b37458d66b46ad4d685a6d68d5a6b42d0d6b49b4b5a45a6b5935a5ad22d1ab5356a356a6b3582e4d5a9ab51ab5359ac1720
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b98cd98d9b0b669b1b3636193697272e62da45b34d99ac32369a6a5b3398c9ad35a356a366c5ad35a0d5a6b2d10dad19cb4d89b670cdb618d66b0b66c6d1b36361b11ad93666a5b4ce63620d69acdb0736c1d986cda6cd36c0db06ad4b95a72b4356a5b2b4dc5680d996b1b362d9a46b5a29b358d6b506cd35a66c3569ab64369b581b32d9b0e9b4719cc8b59a6cd3661935a5ad1b362d66b06b4d96a235a6c6cc6cd8b5a6c1b2d4d65a89b35a70d969aad901b62b94d5a8e5729cb50d9b346cd686e1ad16cd9a2b6b14da57280
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b3636c366b1c366c6cd87366c0d99ae63a1acd8da69b340da6b519ad4d5ca3836719b326c6ccd931ad3636c71b1ad8370d66c6cd35860d675a3639c1b633b1366c6cd86d9b01ad2d4d95a8e70da56d326d2b66473606cd99c9ad38d9c0d59aa6cad9b193656cd321b39b00d9d3a34d1b3a7469a0db1b45ad62739c36e072d69b44dce1b9c06ad4d672c356a9b2cdc5830d669ad34d9865ad359b0a6b58cb6b146cb53665ac8b59b3614d66ad472872d368e69a35a9b2d1b3634d9a0dc6d6835a69b31b362d69ac18d666ccd635a86c6cd3599ac30ce69b1b31b4d9a369b46c1cdc16ccd635a6b1b34326cb668e66a5b48b59acd8641b62cdc4da6d616d89ad9a39d0db035a6b46b4d5a830
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrrllrrrll part_llrlrrrlllllrrrrrllrrrlr

theorem part_llrlrrrlllllrrrrrllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b34d66c32d9b34536c56ca356cd196d629b362e50d69a6b1ad35a3669b06c6b363665b3426b3569b0cd66cd845b336369b1ccc38b669b33585366cd196cd9a283659b26cdb0b6c4dac6e1b81ad693696b4836c5a9cd1b39361b5a2b6c536c5a8d66b61729b4e41aab5a68e595cb4d88365b1aad646d8a6d8da46b4d66c359ad0da6c1b2d4e665cc8b5a6b3614d65b1ab6691b58a35a6c6b346cd8b5a6b41ad98a6b3569b0d69ab501cae4d5a395a72d0dac6d86e1ad1b58ad9395a81ccce4d6cd1b5a1ce1b536383599ac6ad4d68e5a680
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrllrrrl part_llrlrrrlllllrrrrrllrrrr

theorem part_llrlrrrlllllrrrrrllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrrllrrl part_llrlrrrlllllrrrrrllrrr

theorem part_llrlrrrlllllrrrrrllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlllllrrrrrllrl part_llrlrrrlllllrrrrrllrr

theorem part_llrlrrrlllllrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlllllrrrrrlll part_llrlrrrlllllrrrrrllr

theorem part_llrlrrrlllllrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d2da4d71b1ad4d6a1b1ad398d69b60da6b5a4360d996cc9ab4b5c6c6cb4d68c6d039ba0c
  decide +kernel

theorem part_llrlrrrlllllrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36b42b4db4735a15a8d696ad46cad51726b4b55ab0d696ad622d90d69ad15a9ad35a35a6b42b51ab52b5356a6b4d86b358d6196ca0c
  decide +kernel

theorem part_llrlrrrlllllrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d95b39668d6b40d5aa6d8ec0d66cd8d93364b6566a472cd35a6b46a6d368d0d66b4d8d4da74681b38d6356a6ce9d0b46ad4d9a5a183cce636730ec6c1dd381e4cd9b23cc66db0d8d0dac74cf31835b2dc4d8b69aad436596b480
  decide +kernel

theorem part_llrlrrrlllllrrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad9a5b70db0c6b645b5397265b286e363364cd9b260d71ac6ad4d96356a6cb0c399c9b34d636cd81b9359acd81b363366d1866d3366362d666cd8d864d66b4d865acd66c286e71b836cd36366c6c0d69ad1c6ad94d5b28d834db3472d31b633663a6b43666c6cd8d861a1ce2e4db1e0d97389b66c0d69ab51ad4d5cb060e71ada1d9b0e366c741d9b0e71d381ad6996d35686b2d906ccb66c64d9a5ab472b66c46b668a366c6cd86b66c1b26b3359ac6b435b1aad40d9b26b6394b666cc646d9b0d8d369b46cd86b66c1b20d9b361b61ab51b2da4d95c86d9a36b58365b24db1ab6500
  decide +kernel

theorem part_llrlrrrlllllrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrlrrrl part_llrlrrrlllllrrrrrlrrrr

theorem part_llrlrrrlllllrrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrrlrrl part_llrlrrrlllllrrrrrlrrr

theorem part_llrlrrrlllllrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrrlrl part_llrlrrrlllllrrrrrlrr

theorem part_llrlrrrlllllrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrrll part_llrlrrrlllllrrrrrlr

theorem part_llrlrrrlllllrrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad4dc59b8b0e55ca9b5a35b48b4dac6b5a45a0
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x794f2e43ce2ba7451d5d38c83ac760bbc51b9e15ce28de38ae7141b58dac135a71ad3866b58c6d699ac36ad581acd8e35c6b8635acd35c6b01b5a39ad0b4e5b26cb5a45a35a6a6ccd86726ccd9b0d699acd83364366b46d85a6b5a635b30cd1b36364cd936a6c6b4d86cd8da6c19ce881b39c5a68d9acd0753cb43ab51d5a861acd3569b30cd8e716e2359a7334d9871ad359b09d6336b10d5a6d386b4da6d0672e7431b4d68cda9ad18738ce4e669b86d8e0d69ac6b5366c0f49acd66c0d69ada466d4d5b28e035b3346cd9a0f51d68ead41c0
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f8a36cae51e715ce8a0e9d0b6d68dab5074e84d9a6b3619b1cb91ad359b0cd9b344ec5b21ab4d98d6a6cd8335ab86366c5b3630d669b3363661acd8db341e4d9b341b363366c606b58db07a8ead475a41cad4e5a36c5a9cd0d9b34669cb45b5a2b6b14db16a0ee10
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrrrl part_llrlrrrlllllrrrrrrlrrrr

theorem part_llrlrrrlllllrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrrl part_llrlrrrlllllrrrrrrlrrr

theorem part_llrlrrrlllllrrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrl part_llrlrrrlllllrrrrrrlrr

theorem part_llrlrrrlllllrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrrrll part_llrlrrrlllllrrrrrrlr

theorem part_llrlrrrlllllrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x793c8ea750e9d0ba9e5a1d5d3a28ead41d8ec13c6e1c6e31b2cdb26d9168d69ad168d69b46ad2d0db1b60738e991acd6335a636ccd61d6a0d69c6b3631b59acd80e6c59b4da8b16b4d6a35ad0b4d65acc6cad6985a26cd8b4d6a6b5168b6b46c6726cada6c356a3364439e87a3d0c0d9b1d4ea179c4f23ad2750eac75826b35a596a6d68dad03c71b0dce1c6e31b362d3566c668d9699b3636c31b2da6d10e669e4cd1b63636369b10db1b607c8f43a75180d5ca6e2b7161aad539c56e368b039c364
  decide +kernel

theorem part_llrlrrrlllllrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrl part_llrlrrrlllllrrrrrrr

theorem part_llrlrrrlllllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrl part_llrlrrrlllllrrrrrr

theorem part_llrlrrrlllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrl part_llrlrrrlllllrrrrr

theorem part_llrlrrrlllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrl part_llrlrrrlllllrrrr

theorem part_llrlrrrlllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrl part_llrlrrrlllllrrr

theorem part_llrlrrrlllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlllllrl part_llrlrrrlllllrr

theorem part_llrlrrrlllll : start.l.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllllll part_llrlrrrlllllr

theorem part_llrlrrrllllrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acb636696cc8dac536ad1b4359ab361b5a1cc39996b361b5a36b0e62da9c6c45b34e69a6cc29acb5359a5b32366ad11ab4d35a639726c5ab4d60d56a9acad94359acd1b5a80ce56a6ad1ce8ae54da969c84
  decide +kernel

theorem part_llrlrrrllllrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x758eb42b9d14d9a6ccd85a6d4b43cad1e715ca19758eb429ad36399a395b6346d34e60e39c4d9a7333586682
  decide +kernel

theorem part_llrlrrrllllrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1bb0
  decide +kernel

theorem part_llrlrrrllllrlrrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd63699b0da6b1b369833669ac6cd8d9b04d66c6b3636615ad3666b08d99a6cd8d85b34d99b09ab668ad6cc4366ad631b4cdb41b366c63599d306b4d8d9b0e66cd81cda38e4d6a69cda1da30d9a6cc6d358d9b01b362b7161b398d8d9b1b30b66c6c6cd8d84d99a6cd3615b34d99b0835a6ccd86cd61b5386d6368e61b36358d6cd835693669b34d86d35683669b31b3686b58da06cd6b40db3456d29cad46d2b94e5a1acd8d69a6cc2b5a6b4cd8535ad15b528d5b3456ad629cae506ccb5936b46d1b16d38d20
  decide +kernel

theorem part_llrlrrrllllrlrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad359ac359b43670ad66b3615b5a29cae50d69a734c72b94d68db16a7341ab58d65ac86b4d666b0d66b341ad16b4d35a635a9ad1ad3582d66c6b34d66135a6ccd85b5a223666c7331b4d5ac393698db346d87306e0
  decide +kernel

theorem part_llrlrrrllllrlrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab6356cd0db1356cd1c8d9a6ccd86d35a1b5360e5c9b636b06cd98d1b3366355b360db461b36366366c6cd835a70d9a6ccd61b4d5a03ad1ad35684
  decide +kernel

theorem part_llrlrrrllllrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3634e636c6730da5b49acd68e46d363936c6d03596cd87334b5a6c0d66c6cd3639986b34d9a6cc0dc669ad98db0dc36c61b34d98d66c733606e5359acd80da69acd89b4adb11b364d69ad61c86d358d6996ccd988e71ad2d906cda398d8db1b1b0db361b3686c9b670d681ad35a394da68d6b46d61ce0da95b58a6b35a3946cb635b30e94d6b1b5a035a6b1acd61b38d8ce5a6ac06ccd3730d35cc6b60d9acd876836c6c71ad38d9b1d0d1ad9b0e6ccd80d69ad1b3661b4d72366d0371c69ab66359ad0db0ed461b34d98d69cb1b4cd803966a5b6b42b4dc5687362cdc58b5a6b46b685a6b58d6b42d10
  decide +kernel

theorem part_llrlrrrllllrlrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllllrlrrrlrrl part_llrlrrrllllrlrrrlrrr

theorem part_llrlrrrllllrlrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllllrlrrrlrl part_llrlrrrllllrlrrrlrr

theorem part_llrlrrrllllrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllllrlrrrll part_llrlrrrllllrlrrrlr

theorem part_llrlrrrllllrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab668db439c2db345b5272b43666b1acd636686ad8d96a1ab668dad06b46b363669ccc3669ab5836b46d4358399a6cc6cd63936636b1b46c1c3569ad1ab4d1b52b94d5a8e56a6ad06cd3666b0c36b1726ad1cb93561acd3669b30b59acd84dad15c8d5acd16d626d4ae41b32d64da9b1b1738d21ad3358e56a6b472d343569b2d980
  decide +kernel

theorem part_llrlrrrllllrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllllrlrrrl part_llrlrrrllllrlrrrr

theorem part_llrlrrrllllrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllllrlrrl part_llrlrrrllllrlrrr

theorem part_llrlrrrllllrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrllllrlrl part_llrlrrrllllrlrr

theorem part_llrlrrrllllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrllllrll part_llrlrrrllllrlr

theorem part_llrlrrrllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd3969b30cb53669b33585a8d996b1acad9a46b668a6b365a36c436b169b38c6cd36b0adac4d66b361cea1ce0739ad05b26b2d9a39a696cc8b51b38d2e5a6b0d66b361ad687385b5a36c3988b59b1ab4e5a193665ab1ad362d6691ad9a28334
  decide +kernel

theorem part_llrlrrrllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1e2
  decide +kernel

theorem part_llrlrrrllllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrrrllllrrrrrlll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd8d69a6b30d9ab50dad1b5835a6b361acd668738395a9ad1ab535a1b6368e32db15ca6ad41acd3969b30e1acd8d5a6c6b4d0d6c6ab541cb4d39a68d95ca72d1b5a3539a0d5acc6ccb566b035a6ccd61acd66c035a6b46ad356a0cd69b58b472d4da6ad16d621c8
  decide +kernel

theorem part_llrlrrrllllrrrrrllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d2e4d5acd1c5d4c8da5b49ad3a35a70dc4d8d5acd1b86c0e4
  decide +kernel

theorem part_llrlrrrllllrrrrrllrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cae539b5a166e8b0d959b2b1ad6a35ad22d36ad1b2d691682
  decide +kernel

theorem part_llrlrrrllllrrrrrllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b666ccc36b5838db361b666ccc1c36569b8ad1b4e68ad4d9ad15a873a2ce9b458b5a6a56a6cb5365a2b5039c5b26d8f072e7136d81b4d68d69ad42366cd15b629cae51b58ada536b46a1acd8d9a6cc32d9a6b3614d9ad15ad628d9a6ccd865acd9b0a6b62b6c5072ce4dc5c9cd8e0dad1ad690359a6b3626b3568b6b11ad9a36364d9a6cd3586d21e4da35a65b336630ecd871ad9b0d636606da3638d9b6c1c35a6ad46b4b56a81ad356c394da6c35ad1b587383569b2d16cd68a6b356c3946b3635a69b343694d9ac6b5a035a6b1acd61b3638d8d9726ad00
  decide +kernel

theorem part_llrlrrrllllrrrrrllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b62d9395a365c9b58d0d66cd1b3687361ab51b3668cd6b136c56c8359a6e2e4e71c1cda0e5a69b4d1cae53968dac6a7341ab663596a0d9b1c9b386d8da3986b5336c4d66b4723669b586c9b636c06ab66c39c6672d3581acd3671b1ccc359b1b34d980
  decide +kernel

theorem part_llrlrrrllllrrrrrllrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllllrrrrrllrrrl part_llrlrrrllllrrrrrllrrrr

theorem part_llrlrrrllllrrrrrllrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllllrrrrrllrrl part_llrlrrrllllrrrrrllrrr

theorem part_llrlrrrllllrrrrrllr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllllrrrrrllrl part_llrlrrrllllrrrrrllrr

theorem part_llrlrrrllllrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllllrrrrrlll part_llrlrrrllllrrrrrllr

theorem part_llrlrrrllllrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ea3ad4756a12dceb4193a671e26cd359b0ce98e6cd61e06b4b566ac35a96ace5681e39d06ad4d68d69ac399c65b2b94d6a0db03ad1e5a1d5a8ead41ce17a8ead47572839c26b36335a636cd876a0d69c6b3631b59b3603966cb178db42cda6b645a26cb39c58b6b46c5a6d9368b4439c7388d6cc671b689acd8d69b34335ac635b26b359b06ec06b4d5a8d5a9cb36581d8ec1e3c7a1035a6ad46ad4e57283364dac6d5a196b4e6c26b3635a69ad30ec70dad1b81b6b46d68362e9ac6d5a19395a9ad1ab53686d68b4e5a2dac56ca6d8b506dc1acd635a6c734d0ec75901ad356a356a6ad416c8
  decide +kernel

theorem part_llrlrrrllllrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllllrrrrrll part_llrlrrrllllrrrrrlr
