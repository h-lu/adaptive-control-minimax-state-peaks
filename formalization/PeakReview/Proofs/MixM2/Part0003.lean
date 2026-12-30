module

public import PeakReview.Proofs.MixM2.Part0002

/-! Mixed root 2, leaves 52380 through 69869 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllllllrrlrrlrrllrrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74ec39c3a9e661b353a66a86e8d9b0366c733986cd8d69ad0d9b1ad35a03d1b1da35a1ce58e6cb641d33b1a1accd5a6366c356a1ad33359a6a9a359ad0d59ab0d6a71ad03b1e61ce1ae670f0ec66ab51e63b0d9b1a83a746ce981cce6399cc3b19e31ad35a1d8cdb1d835a6b406dac356a3786b683cc6b4d8d691f0e9b1d3603731ab1b69a356a0d5a99ab54c6b3986cb643666b1accd46ac78f0d686cb3658f19d33906acd5335a726ac6ac1ab56635b0d680
  decide +kernel

theorem part_lllllllllrrlrrlrrllrrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x78cbce1d87c3c0d6b9c68c6f0f0cec66b4d68d91b39c7300d5b3986e9365ad3a03c73878e1cc6f1e0e6c73439b06d8e70d8d969cb4396ce0d66c9ab646ac6cd98da06b399b0e3b1e1b8f0734e686cd839669ad31ad986acd53359b1a81b3633e1d363a70739721d8e0d66b1d1acd6399cc0da678cd397268dac1ad38d69ad00
  decide +kernel

theorem part_lllllllllrrlrrlrrllrrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x78cec63b1c763c0ed19f0f06cd96366d36306d63b0d7361d8366cb1b35a6980d9ad86b4e6c366c6cd80e5ac6cf0d99a1b36366c873668e746cd0e9cd86e3a6c06e98d66a36d3707334e6606ccd9363569a366c6e26c72b5350d66a9a6acd58d06b5a39b0dc6c365b236669ccc6cb0e6d1ce878c6cd8e68e6720e5a6c9ccd3646ad1acd98dc6c35c69b88e59a839666b1b2ccd586acd5a607398d8e6c7391b0e72d1b473666c8da0d69acd1b34d668359b1b33586b358e599b2cc1b36366b00
  decide +kernel

theorem part_lllllllllrrlrrlrrllrrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllllllrrlrrlrrllrrrllrl part_lllllllllrrlrrlrrllrrrllrr

theorem part_lllllllllrrlrrlrrllrrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_lllllllllrrlrrlrrllrrrlll part_lllllllllrrlrrlrrllrrrllr

theorem part_lllllllllrrlrrlrrllrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6b0e7360f1c3b986dac0e65ba3873c39ac7360e7874dc39b037386d835ae66c1b334d61cf3a0e6b1cd00e66c6e6c38e736c1f01ab9e1c6c39cb1b1cc7371c6368de1cd8e6c1cd803727365b6306e64e6ba7180dd31adcc736078dd06ba639d8f037a0dd46ac6b7330d69a86d94f26b4d8d690734d9ab01b36b1d83b0db986ec0e5bc31bc369b4368de1d368e741d0d6d61acd46e366c00
  decide +kernel

theorem part_lllllllllrrlrrlrrllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lllllllllrrlrrlrrllrrrll part_lllllllllrrlrrlrrllrrrlr

theorem part_lllllllllrrlrrlrrllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9c6b36c1cf06e36398dc747383b19d8c0ec72d98e71d8e0d99b1b363580dabc4d99b1cb90735d38c6cd366c0366c763cc39c399c9b27358e7439c6c06cec761ce1cb4d36673300
  decide +kernel

theorem part_lllllllllrrlrrlrrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllllllrrlrrlrrllrrrl part_lllllllllrrlrrlrrllrrrr

theorem part_lllllllllrrlrrlrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllllllrrlrrlrrllrrl part_lllllllllrrlrrlrrllrrr

theorem part_lllllllllrrlrrlrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrlrrlrrllrl part_lllllllllrrlrrlrrllrr

theorem part_lllllllllrrlrrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllllllrrlrrlrrlll part_lllllllllrrlrrlrrllr

theorem part_lllllllllrrlrrlrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x74ec9cb5cc60f4d748365e3c26e63399b4d9b381c1b62f1c7636e06366e319ce3a6d0dce0e71b4e86d3a35a6d03606bc71396b98c396cd98c6d2e66e398d180
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5a8db1ad67036c736835ac6b59b06e3741b58db0e7039c78e70d8356cd86cd63a399ac7336681acd6366c6cd81ad8d99b35a0d6c6cd81accd68d669ac359a7335a1acd635a6b40d9b1ad8d9835b1b361ad68d9b06cd81cdc8da6b583d1cd835b272d6b186cd6c1b4d6c8db00da71b63872e46d8e3713961b4e397386c1ad38d69b34366d8369b1b0d6c6c6c8d5ad46cd5a87636c1ce361ce38d0dc9b46b66361d38d91cb66b1c35b4c365b31b836cc6c6c80
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce3a9d36c0e71d39c0f1c3999ce39b60e71cdb03c706ad9a3a71a78e36c74399d2372701e34e68e70e9d8731cdd0f0e71873371c7303999ce3663639c1b34d8d9c3671c9a9ac78f0e6c6e0e66806adb86c6c369b2d99b03669a7335a35ac1ab6668d5a6ad9a01cdd0dc9d35cc83e1d39d403731c738da70e5cc1ccdc9c1b5368e5ad98e86b69839c6b98da0d99cce5c9b0dcc1ad6cc741b34da3666cc73396683571ad35ac06b69c372359b3686e0374e1b91b93a35b631ba439c6e4e00
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllllllrrlrrlrrlrrlll part_lllllllllrrlrrlrrlrrllr

theorem part_lllllllllrrlrrlrrlrrlrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccdc9d0dce0da6d1b6361d38d90e66e638396b1ad46b33661ad98d8d9c1acce8d98d5a1b369c374e0d9b1b33580dce1c738d9a3961b3986b3635a39c635698dcc6e47335680d9a669ab3472d3639c672c1accd34d6699ab1ad306b358d99acd0d669ab34d036672cd1ad86cccd3659a37271cce4d81b358e8d66a7336606b4d9ac35a6ad436c6b603671b1ad1a6b4e71b0e66c1ab2d9a6a46ccd369cb343666b1b2e4d356681ad34cd6b46cc356b2359cd61ad359ac06b2d599a35a8d6b46cd68356b31b1d36036973368c72d9c61b398cd69b1ccc6c35b19b3358d606b5cc635d30da5b358e1cb5a701b36336c58db19ad8d69ac360d99b2c72d9ac7035b1b19ab473633569b41b34cd5a3666b3600
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b399b386d0d6b98e0d69c6b34d668d9cc1acd66a6b6035ad31b91b35a6d0dac0e66ce358e66c1ae669b381ad8d56cd8d60e6b66681ad66b436b0e6d986e80e9c6e4da1cba706b64dc8d6b631b660dc9c6e4e80
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllllllllrrlrrlrrlrrlrlll part_lllllllllrrlrrlrrlrrlrllr

theorem part_lllllllllrrlrrlrrlrrlrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8e7834d6746e0e753721e706d368d6b1ad60da9b46d70dc06cdb8781ad8d99ab8e835b1ce39d0359ac6b46b33a1d3335836da1ce741b4d68d66b300da71cc6ccd1ad8d783366c6399cc66b48f19a6e8cf10d5d319b331ad31ad633b13a9039999ad3364e61e638e71b3472c35cc369b361cc6cec36364d961dc38e9c6cd873301b36366c35a6b46cd61ad358d5a80db386d1a73a39874ae51b98d8e4dc6ce0db271b31b4e3981b8dc366c35c6b0d635b86e3670738db03a5c9a96ad63a2399c9ac6b1b372399cc6e41ccb64d8d668da9c6ce1b51ab5a3601cae534d69b0d996d4e346ad1ab97235a6b403a72d7186b53699b393074d6d30d69cb5981ad35b48d99cb1b2dc6d3870359ac733363666b300
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cce65cf0dc360d6cd86cd8ce71e1b1ce3351b36035b2e661b663666b358da035cce4d86ccd7386c6cc6cdc06cd6c8d66b33667206b666c36733535a0db46cd6cc03c7a1bc1cdc8e9b6439d1ce80
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lllllllllrrlrrlrrlrrlrlrl part_lllllllllrrlrrlrrlrrlrlrr

theorem part_lllllllllrrlrrlrrlrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllllllrrlrrlrrlrrlrll part_lllllllllrrlrrlrrlrrlrlr

theorem part_lllllllllrrlrrlrrlrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x738dd31b90d6d383731b61ad9c6b0dacd81b4e36cc6d80dc9c738dc9b4397380d9768e1d2d7187337386d0db0dcda1e706d36359ac6cd07336c0d9b4e1d1b9c372399acd8366d01ae718d74c35cc71e4e39c6d386e435cc1d3399b9386d806d8d8dc35b385c8e71e1b39c7239c7386ce367039ad680e71c6d2d1b38dca738cd986db00d9a738e706cd1b636c1b36399a2d7311ad63668e6d8369c6cc6cb646b8d3586ce6723671ce1b3635806ad9a358e6c3666a5b62366c6e1cad3568db1ad356801ce8d6cc6b9839c6e4da0d6c6bc61ad3721b339639736c38399ac6b6c600
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d3730de38c6e71a35b4d8e6039b61b6636cc6e6680f1bc1bc0f15e8e36c70db61c46dc39c3635d61788e739c1b9e07386cd6c3666b1b4dc8e5c0e73581ccd8d99c8d9cd8356a6ad46b4d6807c38cdc6d9a1ce39b35c078f80e666d38e61cda6e0dcf039c369d86cec1ad36c369b606b4d9e1ce00f86e387c3c61e386e636cd5a0db1b6b60366e1ce8dd06b5c0f87c1b39d0d6b601b9c38d8da9b6872d9d0da6b681d3c35c73606e7836c0dc71cce46ce5a1b39e0db06b634dc63a719ccc36c6e1b386e38d98399cc6d34d9a1cda3d0e9b4736001b635a6e4d7883a73721ad93a9ab9b1b8600
  decide +kernel

theorem part_lllllllllrrlrrlrrlrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllllllrrlrrlrrlrrlrrl part_lllllllllrrlrrlrrlrrlrrr

theorem part_lllllllllrrlrrlrrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllllllrrlrrlrrlrrlrl part_lllllllllrrlrrlrrlrrlrr

theorem part_lllllllllrrlrrlrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllllllrrlrrlrrlrrll part_lllllllllrrlrrlrrlrrlr

theorem part_lllllllllrrlrrlrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x78f0d39bb8718d5b8e341ba9b990770e0ea6b9c78c70736cc1ce1e38ce9b8dc1ce1e70e0e59cccd86e39639a39c70e71b36334738d9c66b00d733986b58e6731ad35a80e9d4d5ad8c1ce9b901ced0dc36a6d1ad6c6374c1ce3727039c6e4e0e578cf186da63c65ad35ca06da39ab81b8e363ce1c6d3a366c39986cdc9c0d7319b93639c668d7303669ac6b61cb34d6359a72cd06ad368d5a9acd40e666cd4da1ad69c1ae366b0e701d37439b83726d1ad7318d6d3074e3726d003579d0e3986e8f0cdb1d369b0736c1dd0f80f1c6e4e1d1cda335b1b86c9b2c3c672e937200
  decide +kernel

theorem part_lllllllllrrlrrlrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllllllrrlrrlrrlrrl part_lllllllllrrlrrlrrlrrr

theorem part_lllllllllrrlrrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllllllrrlrrlrrlrl part_lllllllllrrlrrlrrlrr

theorem part_lllllllllrrlrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllllllrrlrrlrrll part_lllllllllrrlrrlrrlr

theorem part_lllllllllrrlrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x738b69b3721c39e1cf06c6e6a6d35a60eb6039c5b58d9ce0db1b9839873c39c34dcd6939b21b603e47c83b3ac3c1b77074e1e391a1d9c7386d9c6873398dac1ba37035bb0de0eb1c76383672e439c606d53a764c0
  decide +kernel

theorem part_lllllllllrrlrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllllllrrlrrlrrl part_lllllllllrrlrrlrrr

theorem part_lllllllllrrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllllllrrlrrlrl part_lllllllllrrlrrlrr

theorem part_lllllllllrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lllllllllrrlrrll part_lllllllllrrlrrlr

theorem part_lllllllllrrlrrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cce70f1c73a3703a7473a0d9cc6b3586b3568d66ad0635a733c616b4da369b4239c731e723c3cc706b4d68d69ac1b33598d666b309ad39c730b5a6b4437386b9a6c1b366c1d38e9d06b35a35ac359ad1ad60c74eb0d730b666ce11b3b1b26d0d73360e678c6d8d935a366c69cb035a6b46b35835a66b4d1accd66136cc7586b4d9a6b416b35a20d9a6cd1b363669ad06cd8d66cd06e31ad35ac36c26b4d66b3436d0b6c711acd8e59a3999a6b1acd4359a9acd356839ac6e0d9ab1b44d69acd46d685a86cd8e71a6b4366c366ad0e9c6366ac6c71366b34731b466ccc8d9b19a9ab46b3351b34d358d966a1ad358d5a1b34c6ad349acd358d66b0d668b540
  decide +kernel

theorem part_lllllllllrrlrrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e36c770ee06cd8e69b0e71b3639a03b1ce3706b4d9b0d69cce60d69ac6b4d680e9cec78399b31ccd9b01d8e6738366cd1acd9a1acd359ad00de3c39c1b339c7386ce0d9a6b46b34d9a3666a078e35ad30d69a6ad4d86cd6981bc7873835b8e3986acd99a9ac0ec71ad6986b35a636a035ce370d8e71ce06e3336733986c6d681adc6c69b8dc0e719c6cd9a3636b406ce70f1e1ad83cc6c76361b6363c6873398db19b6306d36369b0d99b3035a746c6b4c6cb4d8e635a60d9ce1e3c366c1d8d8f1b0e66c366c6ccd83669b346ad06b4d68d98d698d699b1ad300
  decide +kernel

theorem part_lllllllllrrlrrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3636cdb0369b9b03666d6c6c1aece036e1ae70d9b1b361b398d9b01b70dcc6d35a366c6cd806cd9b360d9a78f0f1e06cd366c399b1b360366cd9b06cf1c738366b46cd366c00
  decide +kernel

theorem part_lllllllllrrlrrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lllllllllrrlrrrllrl part_lllllllllrrlrrrllrr

theorem part_lllllllllrrlrrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lllllllllrrlrrrlll part_lllllllllrrlrrrllr

theorem part_lllllllllrrlrrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cbd60f23a7386b399a358da6d8f0d9873341cda5cd98835cc6b939c730dd1cd681cdad11ce3731b0dcd1b61b8dc8db46e3839c78c0dd3351ace5b26c72d340e71ac734d8e59a1ce3663723969b0e6c6d8e1ad91b8e3939681ab5636669b335035cc73369b06b35a1acd636669b3350d80d7c47c87387332db1b47386e33470d7334d4c1b70e39e1c37987b0736371b360dc6e036c6e586b58d6b0d6ab1b36560366c73399873a360ed8735878d8739cd835b31b1ad3836e1ccd0678b4d96c9b1ad360dd381ad39b0d9b1b0d9b1b2399a6b4366b47361b36361b38d91b334d683671b6364d6836669cb34d61acd60736398e6b1cc2e669b0d726c6cc6b34d98733661b00
  decide +kernel

theorem part_lllllllllrrlrrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b66767035cdc3781b36366c78d39c8e6734036cec1f18d9b34e5b1b00eb6b43781af1e1b8dc16db3836d9836b46b46d635a0e701f1c35ce3670b6d1e1b4d639ac1b00
  decide +kernel

theorem part_lllllllllrrlrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllllllrrlrrrlrl part_lllllllllrrlrrrlrr

theorem part_lllllllllrrlrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lllllllllrrlrrrll part_lllllllllrrlrrrlr

theorem part_lllllllllrrlrrrrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cd8e6c359ccd1acd986b366c399b303b26b835acd0d99ccccd536716a1b95870d5a6d2d91b466d3239a6c6cd9b0d9b0d9b1b074d8e61ad3669ac1ae6568d6ac386b4d5a8d6b0d8d90d672d1c726cd359a368e46b3599a1ad636369b0d669b46cd60d9b1b3606b334d35a6b46b46a35aa359b1ad1ad35a366c1b41b63366c70d723599b3631d072d3635a9b06b358d8d35355366c6d168d66a69a6ccc6a9b36362d0d69966ccb0d59ab06cb535a34d4d6961b38e70d9c6d0d9b1b30d9b1b361acc35a6c6b4d86c6cce4d0da71b386cd87336351b36366c335a6c60d69b1acd1ad33660d9c569cab46cacd9586acd5835699ac6b1a0
  decide +kernel

theorem part_lllllllllrrlrrrrlllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6371c3972369c9ac39b1b4d6b437072d986d8e6c6c368369b361b61b6359acd0dc1b8e36c70736c36c39b46c3666cc1b3366366c35a6b46b4d686d4d66a0d96b4d8366b1b46b4d68e6c1b40d99b31ae4d8da61ad363969b0d5b31b472d98d80e569ac7368d8d98e5366668736b0d8d98d99371c5a35a6ad4735a1b36361b389b363341ad3599ac3566a6cb4d396680d69ad1b2d935a1b359ac1ad4d5a3740d9a6c73346cd98d8e661ba36371c36668dc71c9cb0da6c6cd86c7334d06b34d99a8d669ac6b9336606b359a3959a6ad0d6a6b35681acd3569a366b0d9c0
  decide +kernel

theorem part_lllllllllrrlrrrrlllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d3668d9c9ac734d60da6c6cd1b36371c36730e6c6cc6ce40d66c6b3586b358d669acd035acd1b3996a6ac1d3ac0d5a6ad1ab4d96a1b361b8e0d69ad1ccd35a1b34da399c9b346cd341ad3668d5a6b4d6074dac3706b35a35a6ad4366c390
  decide +kernel

theorem part_lllllllllrrlrrrrlllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lllllllllrrlrrrrlllrl part_lllllllllrrlrrrrlllrr

theorem part_lllllllllrrlrrrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lllllllllrrlrrrrllll part_lllllllllrrlrrrrlllr

theorem part_lllllllllrrlrrrrllrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d8f0e6cd86ce35c1cd9c366c0ed19cd9cc366c39b4683b1d87670ec1b4d9b0d9b0d9b1b34366c73639c1b361b6366c36603666cc6cd36686cd8b34d9b15a366c569b362b40d969ad1ab535686ad4d4d5a61b360
  decide +kernel

theorem part_lllllllllrrlrrrrllrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x76c6c3cd8371d36b4366b41b3636c6c1ce746e0d9b1b3603b339d075b06d8d6b46b5a1b366366cc0d9b1b33583b1d3a369b41ad35b00ece1d9c1e71d0ece81ae668d9ac39b1b8d86cd983666ce635a391ad61b368da6b46d368366b40365b369c272ec46d8e70d9b361397621b398d6c4d68e71ce8dc1ccd9b09b363a41b33668d66cd0d9a6b46b4d68399b0d9b1b36135a6d1acd685b348d99ac6cd36686b358d69ac1ad4d68d69b41b363626b4d68d9b0d4e50d6b466d26a72a738da70b46cd3668d68d64da668d9535a6b46cd86680e6d19cc9cd2d1b2d9365a86d6c2da4d5a365a9ad06b353568d5a6b40
  decide +kernel

theorem part_lllllllllrrlrrrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllllllrrlrrrrllrlll part_lllllllllrrlrrrrllrllr
