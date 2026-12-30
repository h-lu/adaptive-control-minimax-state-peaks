module

public import PeakReview.Proofs.MixM4.Part0002

/-! Mixed root 4, leaves 58459 through 77923 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrrllllrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab66c3636cd8d9b0763a0da9b1d998d839c5ad38cd651ccb59c6a83656ca3666a6b346b351acd89d3a38d1ad358d5a6b43669ad1acd839c6c1ad3b06b4d8d63993669a3669acd1ccd986d360da7606acd36359b1394e8d669b26ac6c1ad358cd4d63669a6a6c23b3347663a1cd8736361d8ec39d0d69b466b34d636360dd1d3a1ab59b1b03b1d1b1ad38d59b073363666cc07663a363a673343a747386acd6366873359b03669ad1b363669ad0d6b01ad359b0d9ab43366c63636a6d1cc738c6c366b1b361ab4d635a19b3366c31d31ab5359b0d9a366d18e60e6ad1c6738c6b1ad8d8d8e718d9a1ad336363398d99b1b1a9b00
  decide +kernel

theorem part_lllllrrrlrrllllrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e2d935a34d69b87386cd8e61b38d986cce48d69ad1ad31b38d366371b1a6ce3436666cc6d2d980e56cd0d5b31b1ad346cc9ad6359ab0d6b1ad606ab6683556ccd98d68e5a469ab6636b0da4c3572d35a3919ad8da3931366c69cb4da5c8d69d2d0d66b46cd607386b4d6c369b60d9b46ce0d86cd34db16d274cb991d8ba4e5c872d356a35a72e40e70d6b1b561b58ec1b4db0e9d81b06b335a74b46cd61b358dc0e6369b46d38738e706c3572d38d68da61c6d38ec3a70c0
  decide +kernel

theorem part_lllllrrrlrrllllrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b334d35ac6b3436c9ac366c66b5b0d9b06cd8356cd1a7339a356cc1ad35b035699b3366c3586cd8d86b598d9c0e5a72d1d2d472d4c35b1d1d9a3a1ad8d61ad36c359b0e9d8366c6e0d6b46b681accce9a359b0d9731ad0d5a66b3586ccd983599acd86b3661ad635a0399cc7631ccd33661b98dcc3986b353598d668d669ac6b4c6b33580
  decide +kernel

theorem part_lllllrrrlrrllllrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7334d9c730da6c39c6c6c3669b361acd8d9b06b6636c1ad370d60d9ac731ad361ad98da35983666b3473346ccd366c6c6b0d9c6c1ad63663599ccd361b38d80e666a738cd91ad396872d3a5a359cb40d99ad8d86b369a1ab5b0d6d8371c1cb4d8d9c399a6c6ce0d666c9b61acd3a06b58db0dc71ce0d66c6b361ce36358ec78366c76301acd359a359b30d99b1b1b4f0d61b34d9a0d6a6ad46b358d6c0d69b1b33668d6a1b36356b1ad40366c66cd8c6cd8d36661b334d9b31ad1b6381accd998d666ccc359ad335b1c06b3598d666cd34359ab1ab5835a9ad46cd6366b00
  decide +kernel

theorem part_lllllrrrlrrllllrrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrllllrrrrrlll part_lllllrrrlrrllllrrrrrllr

theorem part_lllllrrrlrrllllrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ec3a33b1d84dc69cd1ad8d86d875a3b0e71b61ad83cc0e9b19e38c6cd359b0db0e66c6ce1d80d9c69ac6e3633661b38cd6369c66cc1b2d3699a8e5a74b40db1c731b4e398763b0e9c36678c6cd83b4761d38738cec70d9b01ccd8e66c399b1ad361ccd8d6c6c03b2d91e5b21b34d98d6731accd9b035b1ad46b66cc035753a8d6746bb03ce0e69c1ba2b9c6c763b0761b63a743cc06b638cd98e666c35719b31cb436c66c9b33474b64e96c81d8e8e70d9b0ea761ace9c1ce366c1d333660d9b1ad1ccd6c366b43999b1acd01b4e666b4c6ccce668d99b06cd9359acc3ac7300
  decide +kernel

theorem part_lllllrrrlrrllllrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrllllrrrrrll part_lllllrrrlrrllllrrrrrlr

theorem part_lllllrrrlrrllllrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d4ecd0ccea6b346b6475a13d87b06753a89ad68d5b360da6c6cd8370d6cd86e6c1d8ec0eb46cd346b661d6a0359a6b46d3636b41ccd37306cdb0d686b334da8e686ad63a3589ad36d0e9d83a6369ad873611ce36c367839c3666c3669d86b3b074e1d3c358399b346d87386ccd86ad668e3666836c761d8e1d63b0e706b636c366c6c3a71b360da6ccd8735803a5762d1b363b0e6366731366c71cd386cccd698d667300db568e85ab64da3a6a371c3699a9399a6b5a36c11d99a6b3620d9a66b34d86ccd661b3363661ab4d6a35a1b4cd626b59b0d6d0d635b1ad846b4e358d968d64d99b1ad1acd86b3636706b9886ce8f0d9c3666ce13666cd1ab586b5884
  decide +kernel

theorem part_lllllrrrlrrllllrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrllllrrrrrl part_lllllrrrlrrllllrrrrrr

theorem part_lllllrrrlrrllllrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrllllrrrrl part_lllllrrrlrrllllrrrrr

theorem part_lllllrrrlrrllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrlrrllllrrrl part_lllllrrrlrrllllrrrr

theorem part_lllllrrrlrrllllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrllllrrl part_lllllrrrlrrllllrrr

theorem part_lllllrrrlrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrllllrl part_lllllrrrlrrllllrr

theorem part_lllllrrrlrrllll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrlllll part_lllllrrrlrrllllr

theorem part_lllllrrrlrrlllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab99c7709ace399c1b39e0e703cbc6390e6356a6ad46ab5b144d69a6d1b38d86b635c3666d0dc6b606b34e66c1d8ec39e0e9e1d3b035a6cd86b635b01acd35a356c6b46b360d66b0d9b1ad361ccd986b4d70d69b0d69b86d3606b58d9cc076339b18ec6359b346cd86ce38369b1b1ad8d86cd366c361b4d6369a0734d6cc38ad694d69ac6b15accd6a366c28d56b63286ad4d5a8e695b288ea751738dc366c6cd835b1ad6c1b4d6c0e71cc6b4d1b36366c6cd8359b4d80d695a8d5a9d1b8ad94f284356ad51c5d3c8e4d69a6ad1d3a360f43aa635b15b4a67653842
  decide +kernel

theorem part_lllllrrrlrrlllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x753cb42cf3173369b0ec359b0d69ce0ea651d5b35860b7457568c9ec70e93d9879c60cdce16cd6c366c366c1b3639b0d9b60da6d1b381cb6c71b8db06c35a6c731b3398d606b358d9b361b366c0d5b61ba0738cb5b1ce1b360e71b86ce1cce60d5b370d9b0da1ad8dc369b839c6e0d9cc7361b36035a6b4d66cc1acdcc6d1b4e01b2d96cd89ccd8d9b03d9a60d96cb5399b06d7326cd8d801bc53d27b3186a6b663365a635b36866b636366c358356d1e86d6cd0f603b319b2d31d3a07ac75a1d00d752e4a364
  decide +kernel

theorem part_lllllrrrlrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lllllrrrlrrlllrl part_lllllrrrlrrlllrr

theorem part_lllllrrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrllll part_lllllrrrlrrlllr

theorem part_lllllrrrlrrllrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb4d68d69ac74ceccd0ce5d8635d19e21ad35a3671ad3615b8a6b4ae5076626e368e46b5a4d6d2339b5182
  decide +kernel

theorem part_lllllrrrlrrllrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3635ad46c369ab95a0b599ab3361b2da47649cba435aab5586e1b3559aac39c1ad2b59ac568d695ad4d6a2b505ad3334d68d8d6999a72b5a986c35a5ad30d96d31366c6b620
  decide +kernel

theorem part_lllllrrrlrrllrllrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74d5a8dd0e746ea0d9c6c366356a6ae51ad4d5a86ad6366b0da9acb5a606cd8e7473681b38356a72b991ad4e1ce35a9d06e8d8ec1b31cae64e65cc8d5a9b435ac6b61b2e99a35a0da6b46c7335a9ad40d9c0e5c9b19cd68d8e6ab664783671e383661acce9663636669b2d93a35ca3a986c0d66cce4733ac61abc666a3669b2cd8d80
  decide +kernel

theorem part_lllllrrrlrrllrllrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x738b6a6d18e5b23a4d9738d9c1ad875235ce2738b9c474dc86d98d9ac3a6b59036a6c3729b9869b598db34346d2da91cb926d3b0d9b0da761b360dc7360d666b3611ce2e7139c5ce23997389cb90e672733987334e71b06ad34d669b0d59c6ad4e01ad6a668db30396c9ae4726b4cda46c6cb64e5c8d6935a6c6b6236a0d972674ccda6ad918d84d99b31b8ce58e718735a86adc6688
  decide +kernel

theorem part_lllllrrrlrrllrllrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrllrllrrlll part_lllllrrrlrrllrllrrllr

theorem part_lllllrrrlrrllrllrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e4d738d0dd983d1c3ac6ad4e5c96b341bc1ead0e0f1c70ec71b70e1b36c36d8367361b6c06ccd8d669cc35a69acd36072e637866db0f03ad1ab4d3719ac78c06ad4d99b30db19cc6c6cf0e586d339c36371e1ccd0366d1ad4d5ac0d9b46b33668d666cd0735a6ad4074d9cc366da0f46d80d6738e1db075a3e41ad9b0f41accd666e1b43ccf0e0d669b46b4da3683ad31d90e71c73a06d8ec3b0e9d870d6ad1ad5a0f19e31d38e61b3359ca6b0e71c6b3598d980e66c7339a1cb668d96b340e6669ad986d46b334dac36a86ce3b438d9b1d68706ad36c36c356c6d86d81b358e8d672e4760da99b5381ce3636a35a6cd46d35a00
  decide +kernel

theorem part_lllllrrrlrrllrllrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccda70ec71d8e835e31b5a1e335a37361dc1acf8700f31ad86cf8cd680db1b1ad38763a3b87606dc3c36d8783999cc738d3c60d6cd8766c1acf361e06d9b0eb0d999d8e01cce636730e6731acd6876335cc3b1c6b600e6731b1d3b0d9b0ec9d986ce9c0d669acd06b4ce5b1d33686ab4d5681cce98d8ec9d986cf2741d98eb0d9d4e81acd359a0d6c674cdb0e9c6b60d5a69ab4d500
  decide +kernel

theorem part_lllllrrrlrrllrllrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrllrllrrlrll part_lllllrrrlrrllrllrrlrlr

theorem part_lllllrrrlrrllrllrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b35a366d0e71cccdc1cd8d99b80d69ad90d9ad1acda5b04d71b1b8db0d9b06b70ee0d6e361db01b8ce6d86dc0d69b4ce4d9835b1ad1cccd9b0d999ab9c00ec6c6d334e6c1da36366c736073359a730e9b1b3639a06cb64d96c87334d668d699b46b4d35a09cd8d6d8366d8399ccd86cda0d738d86d9b06b71b0dcd80dc6d86db06ce6c36d81ad98d8da70db87835ac6c6d386db0ed01b3339c6c36999a6ad9b0359ccd1b33634d6cc00e9d19b636c274ec8cdb1b610e6d86b469acd5a8d69ab5834731b6635acc356a359ace1359ad1b2d359a1ab35a3566b41cd88da6c6c84
  decide +kernel

theorem part_lllllrrrlrrllrllrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lllllrrrlrrllrllrrlrl part_lllllrrrlrrllrllrrlrr

theorem part_lllllrrrlrrllrllrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lllllrrrlrrllrllrrll part_lllllrrrlrrllrllrrlr

theorem part_lllllrrrlrrllrllrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3398d9b386d87389b635cc3a71db00d66e336c4365cb93135bb0f4391b8d36c66d9b0d6b21cb6d680795ca68db1accd75466c0366974e8ce663746730d986b2f2719cb1b0792758e391ae59b1359a5d368d36358d43a9d690e746e80
  decide +kernel

theorem part_lllllrrrlrrllrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lllllrrrlrrllrllrrl part_lllllrrrlrrllrllrrr

theorem part_lllllrrrlrrllrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrllrllrl part_lllllrrrlrrllrllrr

theorem part_lllllrrrlrrllrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrlrrllrlll part_lllllrrrlrrllrllr

theorem part_lllllrrrlrrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb64d4d5ad1b3a33a67668635acc1ab5a3a56ccda70a6d41e49d38c2
  decide +kernel

theorem part_lllllrrrlrrllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd335b4c7661b33661d3a0d9c6399a6d391b638764e64e9a1ac35b299aac3a5aa4dc71b1d638e86e4e8d5a3636e1d1ad8753a074e8e743366c73361b3986ad3560e5c9ac6b46b4c6e370d68d9b0e719ce31ad01ad5a8d6b506b4e8ecc57b0a6ba508d69acccd6661b5a1e88f19b386b1ad98e718ea61b3346b4d56ad0daad4d56a0e70d66b1ce1b361d63ac3981d2e671d3a3a741b30d59a69acd6363668e717389ad01b36536b41d392b359a6acd15ce28e5a572d8e5b0a6d69426d4cd664e5a39690
  decide +kernel

theorem part_lllllrrrlrrllrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e8e339c6e0d35a669b36361a3965aa356a93731b19b3636631b663633669b318732d99936a5aa0
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74b563c8d6cc738c3a743663966b91ba3c39c363539c66f078e363607a7467a3a7406acd8d6a70d99a731b1b3666367301d66b43ad81d3a8f43a9d90e70399c699b334c6d9b0cd9b186d38d35698738cd98e5a1ad8d68da35a63b1d86c356b4d8d8d983669b1b31d3a346ad9a6c6b0396c9cb691ccd986d69ad06b358d66b0e71ac36b635a035a5b6273371b06d9636cd06b2d9356ce0db2c6d9a03999ce31b1b5361accd9a63666ce0da9b41ab536356b346c06ccd365b272e4732e646ad4c0
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d396c8d8f51c358ead686b35a3719e26c738e3c4dc67206eb607acd683873750d8f1c0e6719cce4d878e3636ce0d8d69a6b4d86c1ab58e96b072d8da366399ce1ad1b4d8366b46c6b706d8ec36d81b339b18d6d8e06cd8d8d6cd0d6c6d86db03666b4c6b69c0399a6ccd86b4da35b26d01ab66369c66cccc3a6ad98365a6cd8d86e38de0d8dcc6c369c6e8733c1b98da076635a5c9ae4d8d9807356b30d66b335983746e83671b4e573237500
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrllrlrrrlrlll part_lllllrrrlrrllrlrrrlrllr

theorem part_lllllrrrlrrllrlrrrlrlrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b5a68e36636c675a386b5ad3606b1ab598d5b360d86d33a60d969ce33666e30e719b36606cb4e666ccd986ccd9b301d63ac0db871cc6d6c36c3635b1ac68dd1b86c74e341ab5399b3986b687336730e5b40ead358759a6b00d5a763a34ec74686ad399a73341ad3999a673334c36ab541ab5363666cc6ccd98738b9c4e7173880
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3b31d8370ed1d86c3a66e1b60d9b33661b1ce34d9b0d1b538e560d978cd1d3a346b56a3686b598d9c635cccc6d38c0d69a6cd83b31d987663b306ad472e70d6e0d99cc35cc770365ce361ad9b06cce61ae718ecd80e5a7272d390733a6363c66c78c6e6c3363cc61cccd6399a3999ac733406cba718d97638d0d96ad46cb56a0d5ab31ab5661b536a835b26b646b635b06d936c8d6c9ad900
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrrllrlrrrlrlrll part_lllllrrrlrrllrlrrrlrlrlr

theorem part_lllllrrrlrrllrlrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd36c6d60d676c0d9c68eb475a1cb0ecd1e61b36346e60d9b61b86ec706c6b4da369c361b5a36b43b1d6835b36366b40d635a6b586b4d686c0d7361b6c1b9b0ec1d8d8e63a69cc1b6c36e0f1c73872d836cd86da1b38d9c399b036c763b07639c1cd8d8d6cd9b03666dad01d8e63a68d69b1b5ac1b363b400db86c6c763c361d3a3636c1b93634e719a36cd86c6c6cd8d98d06dc33b1e0e99d383719b4d86e3369b079ad0cddb06c3ac761aec37003569b370d98d366e1b361a1ab4d9cc6d869b398d6c341ad39c666ce34c35a6cd8d339c6c6981ab536399732738b9c61b2e64e65cc80
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e58ce71b8738dc1b0d9ccdc35c1b86b9c35ce0d83972d31b96339c71b38683b38d1ab58dc6c686f38c0da6c6ce0d96d8d1e370dc3671ce1ad81ccda35b43666d91b2da06b39371e1c9ac6bc70f20dc71c9ac6ce8d1b4d9b0f1cd6c0e6d1bc0d9c68db1b1b3a781ccd9cc01d96d8d0e96b68e0de719b1bb0c06d64d5b38d30d5b8cc6ad6c7183751d4d733303ad91ad4d6c86f500
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrlrrl part_lllllrrrlrrllrlrrrlrlrrr

theorem part_lllllrrrlrrllrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrlrl part_lllllrrrlrrllrlrrrlrlrr

theorem part_lllllrrrlrrllrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrllrlrrrlrll part_lllllrrrlrrllrlrrrlrlr

theorem part_lllllrrrlrrllrlrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b535a8d3671b33663686b4e356a6d41a35d3a30d9c669b4cd1b363635c63666cc6c6cd8c1cacd56365729acad941acd6b09d356cb0dad0e42
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cdc4da8e9acc3c70da9c72b13b19d8c6b5a35ad04e5a669ab64e356c9c366c3696d2439ce31ea1a72b363656ca26ad35b1a6b63435ad0daad510
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad98cd5b1ab61b1ce26b358d66b0e71d3a06ad0d6669ccd8d91b36366cd1acd606d4e8356cb64c6ad96c8e0d738cc6b666384d96c9b363b1b58399ce0d8d9b1b4da1b39c1b06cb64d9b1b6386cce706c6cd8dac70d99ce0d81b2d939d86c6e386c73a370dc70d835a738e39339c71c980
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e64d5b638d9c0dc59b1a9b2d358d69ad0366c66cdc26cd8e371ad86e3700dca76334d6935a6b3587663603a5b2cec47b20d6c6b61a7331b34d359872d9c6b468ec5b36358e413656d38db1c1b2d6c6b6681ad4d8d9b0753a8d69b306cd8d8d9b86ba3703666e3670359ad8e61adc6c07993ccd0d9a6cc35b8dc361ae71ad80dab5a9b0ec6cc06d8d66cd8366d8371ad68736c0d99b8e0d9cc6b46b636c1b33660d6cd86d9b06ce35a6b4366d8366ce1b701ad69b0db360d9a6b351b635b06cd639ad80359ce1b9c1ad9b06d9b0eb41b38d1cb4e4d99a35986d8ec398d66b1ce1ad86cd9b0db03a761b1b336358d6b1b400
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lllllrrrlrrllrlrrrlrrrrll part_lllllrrrlrrllrlrrrlrrrrlr

theorem part_lllllrrrlrrllrlrrrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb64e5a34d6cc6b670731d33366c6c68d99b635a39d0369c1ab5a38d5ae47072da48d6c9ccb646e86e63a335cd8dd06d9c1ce0d6b61bb07387335b3836dc0e70365e4e8c6d2d6ccc700
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ba3639366738dc0d5c8d9c69b26ce3663a6c9cdc07333670359ad1ca764d43a5b3313969ce363670738736c366371b6c0dd1b478db40d9c6cc1b33670e5b361ae6c0db31b4356d9b0d86adad86d81b34d981b96339e871ce386c35b38c71ba3d0ead439c350365b2d1ccd99cc1b8b5ad1b1a6e239d86e1b58d9b0dd0ed1b8072d9365cd886ccd35b30d9b19c9b2d9b18273396c35ad0dc6d8736370e6e06ce3671ce0396cd86b66c1b2d71ae86c35b363603719a729b366721b366c370e636d8786c3719c9b366c370db47806ccdc365b3360dc6e1b1cd63687938d68d8d9c6c6cd800
  decide +kernel

theorem part_lllllrrrlrrllrlrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrrrrrl part_lllllrrrlrrllrlrrrlrrrrrr

theorem part_lllllrrrlrrllrlrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrrrrl part_lllllrrrlrrllrlrrrlrrrrr

theorem part_lllllrrrlrrllrlrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrrrl part_lllllrrrlrrllrlrrrlrrrr

theorem part_lllllrrrlrrllrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrrl part_lllllrrrlrrllrlrrrlrrr

theorem part_lllllrrrlrrllrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrllrlrrrlrl part_lllllrrrlrrllrlrrrlrr

theorem part_lllllrrrlrrllrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrllrlrrrll part_lllllrrrlrrllrlrrrlr

theorem part_lllllrrrlrrllrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x764da9e463a9b5234e6b9646b4e5a5b8ce63078dd40
  decide +kernel
