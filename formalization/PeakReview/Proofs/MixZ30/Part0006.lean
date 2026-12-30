module

public import PeakReview.Proofs.MixZ30.Part0005

/-! Mixed root zero, proposed leaf ranks 27630922 through 27653357. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllrllrrllrllrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd9b1b361cce70e71ce06b6368366cd8d9b0d9b1cce60d6c6b6035a6b46cd8e67306cd86ad4d5b23666cc6ce36706cd80db36366c366c6cd8366c6cd81b66d1b361cce6366c1b398d9cc06b635c366c6cce60da6b0d969ad1b38d98d9b1b360d69b40374ce639c73a0e66c738dd0369b06d9b1b3986b4d9cc1b63a06d363699b4c733a60d9b0e5a6b46ccd9b0d66cd8366c06e71ce1b361cce70e706b4d83738e70e9c3b471d8e0d9b1b360399a74ce63a674c1b361ad35a39c6c6cd874e3639c6e06d3600db271ad9b13a1b373260
  decide +kernel

theorem part_lrrrrllrllrrllrllrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad98dac39b31b660d66c6ce34d9c68dc71a6ce340d66a6ad46d636b0db31b580dcc636c78798f06cd9a6d1b38d3681ad35a36c6d86d8db01b663836cc6d98753b21b371c66e38c6ce335b181ab53568db26d61d4da81cc7663b0e9d0db4cd98d99b035a6b46d636c36a6d40e60
  decide +kernel

theorem part_lrrrrllrllrrllrllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrllrrllrllrlll part_lrrrrllrllrrllrllrllr

theorem part_lrrrrllrllrrllrllrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ece39836cd8d8e746c39c6c0de71ce1b8e0ec761b1d8ec39c1ce39c371b803ad3666cc1d99b31b8e398d9c73803d63719cc6c1eccc738dc3670d9b01d6cc3ab5c6c035b389d1ad9b13a1b36a703d36cd8e83a6e90ecd8e70d9c7381b3369b41d9ce1b3983666ce03d9b1b3079c5b30d6cd8d9b01ecd360ecb586cd9b1b3600f91e66c6b43b381bd261d99a3ccc766c0ecd1e4db3801cab6a366c5e49ae710dab3a80
  decide +kernel

theorem part_lrrrrllrllrrllrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrrllrllrrllrllrll part_lrrrrllrllrrllrllrlr

theorem part_lrrrrllrllrrllrllrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b6636cc36cc6d9835a746ccd998d96cc0d5a9ab51b4da8e9b503636cc6b661b998dccc1ad35a36666ccc6cccdc7181acd6356a36b1b586d636cc074c3b276474ea1e5b27906ad4d68e9d1d3a066d936cc3a9d43666cccd9c63596ccc0d5a9ad46d4db23a9d40d0d996cd8e6c391abb146ce35b1b4398e96d8db0d06b2d9b1b361ad8d9b06cd8356d35b0d9ad0d9c0d9b1b36366c1b361ad35a366b1b3586cd807c533b4e179435ad366c39ad8391bb451b38d9b1b360d9c3a5b3639b0e406d8e0
  decide +kernel

theorem part_lrrrrllrllrrllrllrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e67386b61b6383d8b90d99b363a66c35c73360d9c1ad69b361d35b0720f3335366c6cd81d99a6cd637301ae71ce1ce39c1ce370e67381b360dcce98e71ce0d9d31ce8dc0db1b403d299e6cd8784fa28756c8db398d6c366e0e43ae46dc71d8e1cb987203794c70db978993c99a6cd9ad4735a83b383676260d7319b3792641c8
  decide +kernel

theorem part_lrrrrllrllrrllrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrrllrllrrllrllrrl part_lrrrrllrllrrllrllrrr

theorem part_lrrrrllrllrrllrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrllrllrrllrllrl part_lrrrrllrllrrllrllrr

theorem part_lrrrrllrllrrllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrllrrllrlll part_lrrrrllrllrrllrllr

theorem part_lrrrrllrllrrllrlrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7b3b863ce1d8763c1d6a3b0eb51da03679c31e9b60f3a0f3a1d836cce661b66c1b65acc3b3359801f68e3b8781ece61d879c3b007b1762763d0ed0ec76079c2ec4ec765ac8769b50763b00fb1c78c3dc3b0ec7003eb9c476c6d87387339c0e669b34da6c369b60e719ce346cda01d7388f339c3cc1b334da6c6d31b636c1b638e4db1b801f38e70e74369b61ce03e71ce8763b06d8db0e70079c5b236ba5a3726e439a0f32c6bb4e843e6c6e1b3607b3639c35b000
  decide +kernel

theorem part_lrrrrllrllrrllrlrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7ea1e17b0fa08ee37ca0d95d6a4e5b6636a0f4874be511aa3e5b8c479d873b07386db0dd0f1c0d9b1b1b3364db239c6cc733660e96b64ec8073ba38e70f306b638e5ad98ea103a795ada360794ee33a369b91b01eca33ab9b19c1ea07c3abc70e86f243f21e300
  decide +kernel

theorem part_lrrrrllrllrrllrlrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1fce21f9c417e3c2e643e65823f1c5a8f53726e43a0eac7d24356dad836dc0d9acd9b06cd9b1b3603c786db0db3680e74731b5a35b3836b61ad907ac37583d1b6ce006cce9749cb91e62ecc4e5d21acd69ad01b2b6c69b3671b38366ce3078f0db3686d66c06ada6b46a3d1cd6cc1b9ad00db1c6ae5a3699a9b62da43a6ad6803e7273987361b4e8d81e71cf07386e70dcf039c0d99cb4e972359cb43572d1ab96807ce63730da6d83a5b03cec39d839c373c1b9b81ce06ce363b1726ccd91cb9399b21cb935c8e5c9cba400e9e873b5a41d5b933691cec70dd3073583b6383dd31d0d461ed8c3b98db83c783669ce0766d46c0f91db86e1e3c1ace60db35a743800
  decide +kernel

theorem part_lrrrrllrllrrllrlrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrllrllrrllrlrllrl part_lrrrrllrllrrllrlrllrr

theorem part_lrrrrllrllrrllrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrllrrllrlrlll part_lrrrrllrllrrllrlrllr

theorem part_lrrrrllrllrrllrlrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7d9d8c3a7363636d1b603b3b861d371b1cc6cd9b0db007ad8d9b0766c6cd98075b1e70e3ce1d836e1d86d9b0ee01ad8f4ec1c7a760f381b39d0dce0e6b36686e7400f99d8c3b633ad87003f5ce21b9c6c6ce1b34d9b1ac07b643738d8e71b0d99b363601dad3a0ed69d01bd8ec363b1d87381b3366369b61d3a1b36366c3b1d8037b1c6c738e70366c6cc6d8db0e70d9b1b38763b003ae717339c381d5ce2e71ce1b000
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b8b93b991ce3639c6c39c5ce39c073639c366c366c6cd86cd359b035a6b46b4d686cd8d9b0d66c6cd8076a39c6e1e3c361b2e71ce03667386b61ab668ecc1ad35a8d69ad0d9a6cd86ccd9b006e3666cc738e70da6c7381ad8dc366c7383671ce1b36366c0371b3636639c7386ce39c0d9b1b361b398e6c1ce39c366c6cd801ec71b1ae70371b1b275a3ad0ec74366b46ce875c8ed00d9b1c6ada66c3d286b4d72356b4399b1b33661ab666c03c9ce36364e67386bd181d2b572d1d46b668ea03ccbb1d86c1ccd3671b31b63c1b3398db1b0369ce1b361accd6635a6d0d666b31acd35a680765d8f0d0d99a6cd39c3b341ad39c369b0e66c6cd87334d699d3000
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1dd6c7435a6cce70d5cc06dace907ce33b1c7380f999cb601d4fa48d8f9c7386b981f480
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrllrllrrllrlrlrrlll part_lrrrrllrllrrllrlrlrrllr

theorem part_lrrrrllrllrrllrlrlrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e717388
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrllrllrrllrlrlrrll part_lrrrrllrllrrllrlrlrrlr

theorem part_lrrrrllrllrrllrlrlrrrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1be8f41c7acdb0766c0fa3c06cec760dd3b03674d9b0e9b3606f3879c01b3999b30d9ccce668366cccd98736666cd8c0d69acd61ad359ac1d356b0e9ab6601f47838f5b0ec1f1e039c763b06ce9c1b8e9b361cd839e70f380366ccd986cd9a6cc1b36668d9b336606b4d66cc35a6ccd9835a6ccd91ad3666cc00f33d3b070db336686e706d999b3630f33981b35ac39ad839ad61cd6b00e67b1d8386cd9a6cd8374ec0db3634d9b07a69cd80da6b3661b8d9b06ce666cc36733399800
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7367631ce39c34dc73873606cd9b0d9b360d9b33661b359b30369ad86d36c1ad366b0d69b3601b398e71cc6c9ce39c366c0da6cd8738d9b06cd99b30dc6b4d81ad366c35a6cd835a6b3586b4d9b0036cd6367386dc1cd9b0dce06d3639b0d9ad87360366b1b39c37383674e86e7035a6e1b361ad366c366cd800
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrrllrllrrllrlrlrrrlll part_lrrrrllrllrrllrlrlrrrllr

theorem part_lrrrrllrllrrllrlrlrrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1dec761ce1e3c39c0d69b4db0e9d8366c6cd86d8db006f38e70e67306b4d9b1d8e1b336636c6c01f4e8cec761ce03e719d8ec39c01d94f8e39c7383c6e1e37035d8ce61ce639ce00ea9f3347370db076c7403ec6dc1ce1e3d0dc07d8ec39c3c7873800
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrrllrllrrllrlrlrrrll part_lrrrrllrllrrllrlrlrrrlr

theorem part_lrrrrllrllrrllrlrlrrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e717388
  decide +kernel

theorem part_lrrrrllrllrrllrlrlrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrllrllrrllrlrlrrrl part_lrrrrllrllrrllrlrlrrrr

theorem part_lrrrrllrllrrllrlrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrllrllrrllrlrlrrl part_lrrrrllrllrrllrlrlrrr

theorem part_lrrrrllrllrrllrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrrllrllrrllrlrlrl part_lrrrrllrllrrllrlrlrr

theorem part_lrrrrllrllrrllrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrllrrllrlrll part_lrrrrllrllrrllrlrlr

theorem part_lrrrrllrllrrllrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrllrllrrllrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrllrrllrlrl part_lrrrrllrllrrllrlrr

theorem part_lrrrrllrllrrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrllrrllrll part_lrrrrllrllrrllrlr

theorem part_lrrrrllrllrrllrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ace3b1c6c3359b3463a5d23b66476b6321d34eb39073a370730d699b389b661accdc6c4db306cea70753a8dd0ecb9935a0d69b46ad4d6a0cf27474e1b699b31ad06b4d68d96a6ad41a39747a45b8ced30e96b4c20e666ce1cf0d8d9366d1c1b335936b0da6d835a71b60e71ce1d9c6b06b4d68d5a9ab5069b34d8e71cc6b4d60e61b3363b31cb935a0cd67334d98680
  decide +kernel

theorem part_lrrrrllrllrrllrrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c36b1c3a6d0d6b1b47839ae39875a733636701d8f581d63e66839d06cd9a4db0d9a9b60da71b380d9b1b3631b5b06d363c1b36399a636cd0d669b6078e3c78374e3670359ad1acd6359ac0dad31c36731b5cc1b36359b306d98e0ec7874e1b6671ccdc06b4d68d66b1acd6074c7336366b0f339872d39683a40
  decide +kernel

theorem part_lrrrrllrllrrllrrlrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b468d9ad35a0d69ad1ad35a347366b035a6b46b4d689ad69ad06b4d635a6b18d6b4d680d7331ad986e6639b306b4d6366c6c6ce34738d8d371c681acd4d5a3999ccc73339981b5a631b58dc36cc760e669b334d9a3671a6b4d035a6b47333663999b3036b4c61b6636cc3a9d90d99ce36339d1c6371c66e38c0d5a6b47333998e65ccc0d8db31d98764f21adc719b4c6e38cda606b4d68e666cc6ccd6074c0
  decide +kernel

theorem part_lrrrrllrllrrllrrlrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e38d8dc5a72d0ed8e3987633c63b19cc0db318d99cc78d3c3b1e06d98e0d9b1acd61d9b0f17272d06c6cd8f1c6c3983b2b99b46ce0765733639c39c7380771ad1ad86d39a35b035b1ad0de3c39c39c73839d1e3a1d8ec0d9cc6cd807b3360eccd98738d83e71b86e38366c73c361b8dc366c01ecc3b368d8da706ce0f6c70ed1da1cf073c39c1b6380f2d359a1e719b31ccd366c01ad993a366cd89d0d9d4c0
  decide +kernel

theorem part_lrrrrllrllrrllrrlrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrrllrllrrllrrlrrl part_lrrrrllrllrrllrrlrrr

theorem part_lrrrrllrllrrllrrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrrllrllrrllrrlrl part_lrrrrllrllrrllrrlrr

theorem part_lrrrrllrllrrllrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrrllrllrrllrrll part_lrrrrllrllrrllrrlr

theorem part_lrrrrllrllrrllrrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f638dc61da38ed1e0e67307ae639c39c6e03b398dc367346e06e370dc6e01e359b0eb4f19a6cd807663b1c76386c8f9c70f1d873873a3706e380d9b3475a399c7300fe7473a1cf07339c39c06dc6e1b1e38f87839c1ae98dc8d69b407e3b23c7660f1e83746e1ce036f0db8363e1f07c37681e3c0e9c6da4e874cf2741d33a9d0e99d93a00796cc738e39c6371c6e8f00ecb663c786c738dc1cd8e70e9d1ce007b36360dd8ed0e783a7473839b1b03d6c706f35879ad07b0f581d38e706d35b0dc03b8b9371c6c6ce079e17389ce37435cc36738003d8eb4370e7586c1f6678c1ee3639c701d3d81f2d0f9c66cc0e7a00
  decide +kernel

theorem part_lrrrrllrllrrllrrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7ce23d96d381ecd8d8d9b1b01ad8d66b0f1b36399b01dc8dc3e86e6738076d38d9c0d9e31b38d9c0ed9ce1b1cb98e701e5b398c36c6e1b8dc03cb474d87b2d986e673003b2d93d9b1b1b370d81ecd8d8dc6d86c073a6ce398d9b1b380ecd1b64d69b1b361b3636c35a6c01ee43796ce03d6c873b335b1b007738e70d8e71e3873c036ccd9b1b0d731ad86b98d7300ef1e1e3781b87a3c3d1ec0f87d0074d99b4da361b38dc70e66cc369c6e63a1ce371c00dd99b3839b38dc6c06ecd8dc6c1d35b1b1cd8dc000f38e3c6e5cc1b07c7b906c7ad90f666cd80de00
  decide +kernel

theorem part_lrrrrllrllrrllrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrrllrllrrllrrrl part_lrrrrllrllrrllrrrr

theorem part_lrrrrllrllrrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrllrllrrllrrl part_lrrrrllrllrrllrrr

theorem part_lrrrrllrllrrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrrllrllrrllrl part_lrrrrllrllrrllrr

theorem part_lrrrrllrllrrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrrllrllrrlll part_lrrrrllrllrrllr

theorem part_lrrrrllrllrrlrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4e393a5d22d6a6b51d3a3741ad35a35a6b418e5d2e4d7488dca9e53371b17941b61366d47386b336716ce26d436ac0d66b1ab5874d6b0e9d41ad35a35a6b41a6b3663666cc35ac6b661ad98d6cc0d69ad1b3635ac0e61ab535a8e9d1b835a746b4d6833666cc6cb661d4d6cc3a7641ad35a356a6b506874b5b1b463b6388e71ce19b66c60d69ad1b36366c36706ce2d9ac6cd86ce06cd8e6c398d69d1ad368d80f299b8e2f2874b66c6d868ed8a39c73866da71036c706b66c4d6b4d688dd29ad69ad10d9b1738dc26cd91b362e6c7384d9b3621b38b67136a366c5ce3709b367100e99ab65c89cb91d2bd22d5b26b46e8e1ad2d6a7418d6ac8e794cdc7161cb984e7a51b1b3665b389b50db00
  decide +kernel

theorem part_lrrrrllrllrrlrllrlllll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4e2e9d1ba1d368e741b363a9d1d3a06d8e0d95ae98e99d3a0e9ae9836c7036c6d87636c1b361b38b666cc6cd986ce036731ad85b4d6c39c359ac73835c9ad91d3a1ae635cc3a740d9b1b3606b98da2d6c6b474e86b635b0e6c1d4cf27435cc6b61b935cc06cd98d9ac06d8d730dcc6b698366d0d69b45b8cd98dd19ce38369b403cd6c389f451d3b0dc393b63886d2ba9d1d3a1ad6c635b388e9e41ad8f29d1d3a06d8e0e56ba63a99d93a839ae983c436d31b5a61d8eb4c1b4e1b2b6674e8d86cd9b06ce00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlllll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c36d8366c6cd686d9b036d871b6c38366b61b5b06b4d9b0d9b3606e38e74703671b4d687986ce35a6b43c86d9b0e35b361c1b4d66b436cd835a6b4d9b06b66c0e6cd871b366c3b00da5ad8c74b6c61cb98e5c872da4e5b48d69ae41b36638d9b470d9b19b38c366cd866cd8e1b363366c70366c66cd6386b63366c706d8cdb18d6c66b6300e5c9b473398d686ace5c9ad06ccf0d719c3671b38399b1b63361acd98396c71acc6da336c61b36368db83671c74371c738e00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrllllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cdb0e366cd86d8399b8e0dd1b86db0db073367035b361d873366c3b81d8e36d8706d9b0ec366cd86e6c0db1c6db0e036974c6d8b6c61ad35b072e4e5c8d9ad06cd68e366c6d8366cd1c6cd8db036c71ce1ad8e36740d9b19ad8e1b363366c7073398db19d38035c99ae4c6ce5c9d06ce3671c366cc3671ccd86cd60e6d871ad6c3a1b8cdc706cda370db1b61b60d9c6ce00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrllll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrrllrllrrlrllrllllrlllll part_lrrrrllrllrrlrllrllllrllllr

theorem part_lrrrrllrllrrlrllrllllrlllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1dccc36cd8e6b03b86e6c780db3635a6b41b366c6cd81b66c6cd8399ad3680dd99acd81ec8db38d9b01bb3366c0f646d9b1b3600eb3a1f11a6d5a9ab51ab356b40ed8e0dd35a8f5079075a3acd8d6c0eb4d8d6c6b41b66c6b603ac75b11d9a6c6d3a39a6d036cd8db00396ce2746d8b66b463716b886db18db235b626b6c41aad6c6b616b63a26ad4396cf09ad1ad9b0cd9b1b361c35c5b3880ece179274ba46d9b0e36d36870dcd871b670c1b53c9792792e906ce2d4b99b619b1b38b4366c66ce31ce2e51b3670cd9c366c673303cac9e2b94b66c6d86c6d1b38b00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlllrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7670cece18e5d23b361c766c3a1e33b1c0e969cb47670cece18ec5e620d9ad1c733706cd8ce586b638db4366c71b606cd638d9b1b4366b1c6cd8e0db19b86b6336701b4d8e63a3c54d9c6cd687986ce398e835a6b61ad8738d9b06cd8e6c34e5a1b370dac35b360d9b1b61ad9c00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlllrrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1db30eb4d683adc61d69b36036ccd9b06d9b06d66cd8366cd80dd96cc1e8db3606eccd9b03d91b673803b33661d69b6079c71b360eb6381b66c6cd83b360dd3398d699b4c1d9b01d8ece366c0ecd8d9b06d9ce03ad1d9b1b360769b1ad36836cd8d9b003a5b358e1d2d9b186d8cd9b3618db16cd8c1b5b18dad8c396d8c72db181b335b1b30d8d9b1d356c1b0d9e17363c2366c6b361d1b36366c36c1b366c38d9a6cd86c0ec99b34e66c6cc36c1d933666cd8686cb66c38d9b1b361b435ac71b366c3a00
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrllrllrrlrllrllllrlllrrl part_lrrrrllrllrrlrllrllllrlllrrr

theorem part_lrrrrllrllrrlrllrllllrlllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrrllrllrrlrllrllllrlllrl part_lrrrrllrllrrlrllrllllrlllrr

theorem part_lrrrrllrllrrlrllrllllrlll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrrllrllrrlrllrllllrllll part_lrrrrllrllrrlrllrllllrlllr

theorem part_lrrrrllrllrrlrllrllllrllrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b66c38db361c399e30db361c6cd9b0ec1ccdc703cc5e49cb91d9b0e36cd870f19d8c0d9b19b36386cd8cd9b1c1d33636c66e06b6336c70d6c66b630e66c733981ad35a35b0e5b360d69b61a72d0d9b1b61b5b06cd8db0db360359ad1b61b3635b06b366c36366c6b81b363a39b60d9b1c6cdb0035d31b46d8cec63972371c6e38733983a5a72d1b670cdcc6399d2036cd871d9c31d8cece186e366c3b0d9c6cd68790db1c6d9b0e0792d3968db3619da70c7670cece181b36336718d9728d7319b31ad8cd60db19b3631b62d9b186d8b98db16d8c0e556d8d8d368d9c586ce6c336718e5728d9c6cd871ccdc1b36339601b3598e39972e46b38d663666cc1d4e574b900
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrllrr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b599b31b3660ece0dcd63c1e435b36366c1e472d69ad0f20eccd8d6c6d06da6d0766c6c6d3a35836b4da06d9b1b360ecd8366b4d686d9b00ed8969db1c33c91d6c6b46b5a0f23ad63a1e436cd8d9b0791b6731b60f20367385b4f09aa6cd366c38d9b1b61b0d9b19b38c1ad63366cd8635c5b3c2366cd866ccd9b0e1b363366c6078aad9b1ad866cb478a8e6c7a17363c26a9b363599b360dc366c6d86ce0d9a73619b4e300d9d2d39721b61caad6c71b30d9b1b1b472b1b38db0ec3671a740ea72ab5cc6680d65cb66c760e8f89879b1d0ed88f26366cd8d9ab06db1c1b366c7360ece01d4d5b5ab1d0cd0795ca4d696b62d9b44d5a83e5506d5a8e3e65910
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrllr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrrllrllrrlrllrllllrllrl part_lrrrrllrllrrlrllrllllrllrr

theorem part_lrrrrllrllrrlrllrllllrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrllrllrrlrllrllllrlll part_lrrrrllrllrrlrllrllllrllr

theorem part_lrrrrllrllrrlrllrllllrlrll : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b358d6c366c6e0d9c738e1ad86ce366c366c0d9a6c6b4d68d9b0e71b80e99b4c6b4cd6986cd8d8d9c359ac6b61b3636c03671ccd86cd86d368d9b06ce8dc35b1b61b683671b38399b1ce3706b36701b3635a6b46ce874e8e701ae4cd69c397271cb98e8366c6c738d86b3968d9b0d69ad1b3600
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlrlr : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e370db1b60e71cd8375b06eb5a07a36d8374736c06e3783786dd00e71b1ac6e937235c9ae439c6d3a0371c6da3872e61ce3c70d7306e6c38db361c399cc3ad871d9b0f07337181ad35c8d9ac35a6b46cd835b19b31b6335b1872d8e5b06d2e63696d8c35a72d00de1b61b670db3a07368e6d81b6b66836d6cd03746cd9ce06e8d6c6cd80de1b6d81bc36d73006cd8d8dc9b46b935c8738e9d01b36c38d9b361d83719b8e0dd1b86da36c1b3367035b361c6b66c386d8e36e186d9b0ec36cd86dc0db1c6db0e035c9ae46b4d686b4e8e741b62d9c6365a8da5cc74b660e5b631cb711cb9397200
  decide +kernel

theorem part_lrrrrllrllrrlrllrllllrlrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrllrrlrllrllllrlrll part_lrrrrllrllrrlrllrllllrlrlr

theorem part_lrrrrllrllrrlrllrllllrlrrl : start.l.r.r.r.r.l.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce3670d68d66ce1ad0db871b5b0e1cb986e38db470e5cc0d9d1ce1ce37072e6397235a6b435a6b91b360399cc74cda61b3635a366c6d0d9c6ce1ad1acd9c35b00dc71b368dc1ccd987338d9c6c366b06cd9b0f0dc6cd8743c66d8e0d9b61b61b36366c36e06ce371c074e8e70e99b0e5b6272d91ad35c86b935c8d69ad01ad335c98d6672e4c359ac6b61b358d9b06ce356366cc3971cb86cd600
  decide +kernel
