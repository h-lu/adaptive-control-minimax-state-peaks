module

public import PeakReview.Proofs.MixM2.Part0011

/-! Mixed root 2, leaves 211270 through 229133 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrrrllr : start.l.l.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e736c1dc70d9d9b4d9b06cdb006f9c6c0f3373ad839e00374dc7d87b0f6073c7a0073b7ada0fc007366b60db1b60f366cdb039b701d9b4d3661ae6681d9e6363a61ae67303b58da80d9d69b06ccecd81df07c1cead0e76073b3343d68371b800
  decide +kernel

theorem part_llllllrlrrrll : start.l.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlrrrlll part_llllllrlrrrllr

theorem part_llllllrlrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6f71838f63b0d8f38c75b363670d9c072ece83b1db039b366d0d9cd0e71cc738e601e718dae71b1cc0ecd86e7076c3c1e36d83c7835a6b46b4da1ad3586ccd9a01e71c3e718d9b19ce39c03ccd86bb31b33366c0037c673c07c1cbce63d1b8073b6366c7381b8db1b3636701b98db3366c0e5e3876359ad3601cd8f5a6c0e9b9c1b5b1b3366c366cd803731bb3606ce71ce0e5ce1cde06d8d9b1ac6cd8d60079c3e3836d9b0d66d360d69b340f47a758439c731ce39c1ee0cdb51e0f1e1e3d03569a6ac6b4d6359a1d06cd63a6b46b35883978e1d3b06cd9b1ad3686ce6366d07334e66c074e39b3663671b343a0738e70ec743c7b078f06b4d635a366c6c35a8359ad1cb93c672359a6b34400
  decide +kernel

theorem part_llllllrlrrrl : start.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrrrll part_llllllrlrrrlr

theorem part_llllllrlrrrrlllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cce6399cc39c74e1b4e3a706b5236cd68c35b1ad8733a6399d30d1b69b10e6731cce61b6538e9c36b3271b538359b3446d69ad1a1ad35a399d31cce9868db3620
  decide +kernel

theorem part_llllllrlrrrrllllrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7c8fa0d9b1acd86cd8e71cc0e69b335a1ce369cc1acd63669b340f46cd6359acd073366399b4d8369ad80de38d9ad86cd9cc83d1b66d406cd9a6b34e656a1b335a9ad01b669ad1e9c363cc639c66c9cccc1b3353a6732d1d33590366cd68d6b01cbc5d8ec0dadb980d749ae90d9ce38e718d9721b3cc6c6d1cd3606b359a366cd03ce36361e6b46d075a63b486cdce39c1d361b66c3606cd3a7469b29b43669d38d3653606d6636ccd0da6d00
  decide +kernel

theorem part_llllllrlrrrrllllrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1bc4d99a6b3668369b1cd361ad6c0dae1ae63c0f16e9c3c78763b0e9c0e9e4793cc3b31d9c1078e3e61e674e81ce3c78763b073806cd39d1b1a6cb1d8eb0b4dc50d66c79c4e8e9d1b19b8b01ce2e4d8ed1d68798ec1ce39874e8e74391da6c3b34d839c3a7618eb1d5a1b1c83669ad1ecc7661ce0f58ec23ad1d873874e8c74e8d8e71035ab351b366ad01f893e8f91d8ecc13e20d678b35361ace9d8719b8a72b50359d3b0b71374539a86ccecc767073a19d8eb0cd1e8e2dc506d636ad00
  decide +kernel

theorem part_llllllrlrrrrllllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_llllllrlrrrrllllrl part_llllllrlrrrrllllrr

theorem part_llllllrlrrrrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llllllrlrrrrlllll part_llllllrlrrrrllllr

theorem part_llllllrlrrrrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f0b7a30bf87079781f307638f0ebb8d87cc0f361e1d9a3d01b971da3c371d8e0798e39c8ec7474e70078d9f361e60f658ecb01ec70dce0f98e86ec76007b48cf31d9874e8ec75861cd83d467663cc3a74758eb08d9b0078bd5e3904de8fa473a1c3472e9f05d6b43b3683ad1d9b038f4738403af661c37cc60791b5e3b0c799cc3a3731d1ccec7876386d83a74798ec3a743078e8dcb93a1cce9c73180397873c3b6707c71cce079760ecd6c06db9c7381b998dce398072e9d1ce3a7447383974e8e67388e7000
  decide +kernel

theorem part_llllllrlrrrrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llllllrlrrrrllll part_llllllrlrrrrlllr

theorem part_llllllrlrrrrllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7a6d60bf1c3c1b6e701f13d8366ce70f1e0e71b1ce3606b4f31cc75366035d26ba41fc23ccb1abe873a3705f080e74b69d0e9d1d8d079d41b8dc373b1b360e73c074ce71b2743a66b4e80f709ec1d37387c1b8ba7473b00dc73cc7279c36738035d926ba900
  decide +kernel

theorem part_llllllrlrrrrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.l (by decide +kernel) part_llllllrlrrrrlll part_llllllrlrrrrllr

theorem part_llllllrlrrrrlrllll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b71cd1b3686cd839dacc1cf3078f06b4d63668d5a8399d26c6b5363598d9b46b078db1a3ad8738d630d9b331cd9943a71d98d69876363b1b320d69a9ac6b4d4d61835b36368d98736c371cd50dc6e0d9a472e4d8d99b30e6cb1b51ae6536a874d4daa36a6d41ab520
  decide +kernel

theorem part_llllllrlrrrrlrlllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cf0e366ac6cd39946b3535b28736366a8e69ad40f661d99b34d9b01d6b4399b31acd8d681eb0e9b3356a0d6b1b34d8d8e41cf9b1b03d874d9ab5039dab41e35a6a074b4d5a35a6b0d69ad1ad360d5a839727b0ce46b4cd8d6a69ac1e9ac36c6e1b618de323666c9b336366c331b59ac50eb1ce36631d8e9b46c61b4d9b1b18dacd6283599b1ab4d35843c7a86e86b4d8d66c366d1b341b8d66b236666b34cc3c59d3331ba38d4eb1d160e746cd998738e66738b03566c6b311ae4d7235a6b4355acd4a6d1d3a34e74536ca1ad65368e6674e8a6d941acd620
  decide +kernel

theorem part_llllllrlrrrrlrlll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llllllrlrrrrlrllll part_llllllrlrrrrlrlllr

theorem part_llllllrlrrrrlrllr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x73c366b1b35839a6cd86b4d9a0db61f30f8e1ec71e3806e3a75d8e01ab4f339c19d630d67993a81ce3364f68ec3b4760799ce07a9d1d3a83a0d9a7b1d8730f4e340d6cd1ae6035ad8da1ada6c1e7c18eb5a36c0eb3b19d30c769b00
  decide +kernel

theorem part_llllllrlrrrrlrll : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llllllrlrrrrlrlll part_llllllrlrrrrlrllr

theorem part_llllllrlrrrrlrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x77e607c1bd9c7380df98d9803bf660df8e0e5e7a00fa1f9c006f8679b0b75ad35a06cf38c1e33ba1f06d9a3ad0e9b40dcc79876cc6c3b6360db346d69b06c07d983750de335d3a0733e3878768f0d8003fd061bbe1f9c071f50db4dce303e1f6000
  decide +kernel

theorem part_llllllrlrrrrlrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlrrrrlrll part_llllllrlrrrrlrlr

theorem part_llllllrlrrrrlrr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b771c6e3706e3c073c66e3878e3b3998074ee636cd983c76039c6e1ccdb635b0639c733638738d9c01b3e3c361d79b0e8ec7600e9f1e1b1b8db0f1b800
  decide +kernel

theorem part_llllllrlrrrrlr : start.l.l.l.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llllllrlrrrrlrl part_llllllrlrrrrlrr

theorem part_llllllrlrrrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llllllrlrrrrll part_llllllrlrrrrlr

theorem part_llllllrlrrrrrl : start.l.l.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7c2dbc673a3c07a0f9278f0f35a874da363a1e8d0e9d876d41e1af235ac6ccd9a0e5b31ccd6c6b06d35ac0f48e6b86e8e180
  decide +kernel

theorem part_llllllrlrrrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6f8e3c0ef20daf1e1e8f8037c70fb0e0db3636e29b4366c73658db280e791e66d346ccda6d00de3a3670e6cc736643b1c78e1cd8e701f63b03f03b1ae5b34d9a0770f1c6cd8c0fc70f381f660ec6b5ab40365a9b2e4733364d9b16e21ad935b2359ccc6ad906d34d636c9a6b01ce71b4d8734e8d6a6d035e39cda23878f0f1cce711bb206cd39668e5a6c6e2d9358359ac03979d81d3b06e66c6cd6c8e61cd8e68da738079c378e0db38da6c68da6d1b5368d8075b8e39c3c703b35a31ec3d0dc35a9b51b4d1b4da36680dce39c371b4730e69cd1cce607a366d9b039cdb035a6c6ccd9365c86d368e747380e6e1cc7366c3986b34d66800
  decide +kernel

theorem part_llllllrlrrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llllllrlrrrrrl part_llllllrlrrrrrr

theorem part_llllllrlrrrr : start.l.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llllllrlrrrrl part_llllllrlrrrrr

theorem part_llllllrlrrr : start.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llllllrlrrrl part_llllllrlrrrr

theorem part_llllllrlrr : start.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llllllrlrrl part_llllllrlrrr

theorem part_llllllrlr : start.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllrlrl part_llllllrlrr

theorem part_llllllrl : start.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrll part_llllllrlr

theorem part_llllllrrl : start.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x756cd0e9d13d1e88d8f46e4d7305ab6366c7333542eac4eac50d9a6cd1acd4ec7878c78b4d41d4db41b6a8f0764e8ba9c4d1ccd8f1da26c74c36e1d879b683b06da34f13c5e21b5a36b51f13678e10f3b20da6b4d5a3b176278cc879d03b1b36687366c1b5a3b06ad4d6a366340d99b3478bc4f169a3b8787626db0ec3c620d5b31d8f0b53abc561d8789e32876b503d26b7161cbb8b930d99dc6e1a41f06cab5994d55aa35a6d0c0d5ce2b51d8ad4ef8a878787535e2bc543c3c20
  decide +kernel

theorem part_llllllrrrl : start.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d8eb476684e3e263669b8d7439c39c7383c5686e8ccd8d67586ce33ad306ba35b41cf0e741ce2f13c5a079c6e1c93738e70e71306dc54d5ce3c34d50e706d69a2cec50e5d89ab66c3669cb4d950ba9c4ea7146e9b50b6a753cbc487839d8ecd09e47c4c738dc398eb358399b86ce1d9836719b3661b38cd9b035b472ce66b3079993b3634d03b1b1ab5687389ce8cf106cecd1d84dcc8f1d3a26399b1d86cf072e4ece1ab50d9a6ba681abb0f0ece3347a81d3c3b1ae0dc6e0d5a6b46b4d86ad356881abc71ce1ce272a3669ce39c3537141ab9e1ce1ce26e2ce50d9a6d68d72cf86439ea0e78783a6ea1e1b8c439f15a06b2b54d656a8b66c40
  decide +kernel

theorem part_llllllrrrrlll : start.l.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce366b0e7383b33b1c6cd0d97638d80d9b361ce398766e1b39c1b668eb00dc69ba3b31d9c11b3639ce886f8f07b03e63ce036cd86e1b2d4d5a875a358d5a6cb41d9c36cc359b0ec6d46d406e36c39c75b0ec3437469ba3b1d9843770cee87701ce3b1b83b1b87636740d69b1b2d35a1ad35a355a9ab5003ce1e1ce39d84d9b886ce4e371cf06e39c1d8c1ae363d3b06763a38e713a716e20f1b1cd1b1f31d703d3a0ec6b6876366d9076370ec6e81acd66b0d00d9b47339a19a9b363666cc3346cd68d9ad0cd366d19a1b4da369b0b3666cc535a6b46b4d85a6ce3662c1cce6399b0ada66cc6ccd85366c6b456b4d68a366695b2d29b334ad66940
  decide +kernel

theorem part_llllllrrrrllr : start.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b6c760dc73390eb4f19e21db873706d603c9ad61ccf268f3c370e03c9d1ce4e878cf18f47709e341eb60f836c6c6d8c73668e636c4376c6b983d36c0739b0e6e0ec6ce6878d9b40d9b1b1ab535a369c01ccd8e59ac378b93c5e21f42e6e1b61cdc3b06b500
  decide +kernel

theorem part_llllllrrrrll : start.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llllllrrrrlll part_llllllrrrrllr

theorem part_llllllrrrrlr : start.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7c4dd8e0f19dc31b638f27903c7935cc0d9b1cce61f17278b43c5b62ec4ec5e206b5a3a9e5a7280d9b1b39a35b41cb9363c6e1e3706b7137206cd2d9b13665b321b3639b89b711b938359b1b8f0f1c3a717389b2e40d56c9ab506ccd9b0d9a738d8e4356a6d0d6cd86ad5a10
  decide +kernel

theorem part_llllllrrrrl : start.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llllllrrrrll part_llllllrrrrlr

theorem part_llllllrrrrr : start.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad399cc366c738e7039c6c73361b370dc39b47381b0d9ad8d9b072cd66c371c726cce4d608d5ccd1b36399b06b670d6cd82759b343b347668436e6361e741ae635ce0eb4d9a83a761dc06cd9b0f3835c6e1ec761ac1d8d8f4e881e34d8f61ec1f073a3a39c4e717883b874ec3878d1bcc79c0f4ec0e9b646b3561ce8e873a339c4072e74d6a1c3b1738e9d84ee20d99f166a1b363c5ce2f13c5a01b363966b0d69b361b8dc371e0d9ac0d59ac5ab526cd8b6690d69ad1b36397261ab3568366c6cd86d363698dc7878e1e2cf1606b2d4d96a1b58d9b1acc20
  decide +kernel

theorem part_llllllrrrr : start.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llllllrrrrl part_llllllrrrrr

theorem part_llllllrrr : start.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llllllrrrl part_llllllrrrr

theorem part_llllllrr : start.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllrrl part_llllllrrr

theorem part_llllllr : start.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r (by decide +kernel) part_llllllrl part_llllllrr

theorem part_llllll : start.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l (by decide +kernel) part_lllllll part_llllllr

theorem part_lllllrllll : start.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b6668bc6cd8d9b063556b8e6235b296a8d6a5aa6a366b4669b3316d36370d989aacb59a51ab2d46b2d4c2ea9699a4d5a668d5694
  decide +kernel

theorem part_lllllrlllrl : start.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cb4e695aa8f16d896cd972d22d9b5126ae4b5ab49b5916d4da245b2d2d9693565ce2d226cd725b22d72cb644ba5d24d96c96d26ad92d6a45b2d2e5c9365a5b2d9225ab65a2d5b2c48ba556b535aa2ad5a9510
  decide +kernel

theorem part_lllllrlllrrl : start.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e568f92f24d96a5ab535a2d489d5acd68ab5a9510
  decide +kernel

theorem part_lllllrlllrrrllll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d9a6a3b335a343cc790d6b33934d50d5ccccd4750db1c72365c9a939a731b1ccd98e71ce0e61ab4b4d669a9a9ad06acd5b0dad06b5638e472d33669a68d9cc5a6c6b4d63366c4e5a0d69ab361ab35355a9b2f10366c7381cda370e99a36d1b5a86cd81cce4e71c8e635a69b0d99a66b46ab43571b1b4c35a6c6c6b0d669ac6cd8b358d686b6368d56ac6b506b4d68359ad1b3586ad363661ad5a366cb50d69ad01aad358d59aa6b4b9b10d66b5436b5470d99356b26d61b4c6a3559aad1ab546b4e1ccd1acd1b334d663566b0d669b0d6681cda3750d3539b469a8e9c731b1b26b358d68d660d56a6acd541ad3535598d53546cd2da69a36696e3c34c356c9ab54350ea5572b354d55b2a2ad5b2a950
  decide +kernel

theorem part_lllllrlllrrrlllrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x768e3b0ecc71c8e54f4c761e9c3d3a0763b0ec7606ce6366c6cd1b36399a0ead4366c6ab561b386b4e343671b386cb65c8d96cb641b36366c356ca6cb66c41b33663666b20e671ccd8e71a39c781d5b21b34d566aa358d69986cd8f1c365b8e391cbc60d9b1ccd86cb66c6365b38d0359a9b2d901da38e70d69cea1e1ad2d351ad36a6ad43b0d59a078e3c70f34366ab546c35ac71a39c738761b5a38728d999b26cd339b11aad356686ab54da1ad4da361b2d346cd3539b1369a36666a6cd0d56a9aad4355a6b46c356683b159ca9b2ad995072ad535355663535474cdc33a7586ad538d91d365ae8c366c1cc3996b57270ec35390d74726a66ad4d6a35a6c35346ad954350
  decide +kernel

theorem part_lllllrlllrrrlllrrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e8dc398dd16e39ad1b6830e5b4c72d69835a5b2d34751d239c66e8f42f46d6a36ad41cdc1a1ccb666371a78e7069e38e6c68e761ce0d81ab5360
  decide +kernel

theorem part_lllllrlllrrrlllrrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4d8b93968d69ad166cd28e71b1729aa6b4d68b350d9a5a6a6cd8b351aad3535560
  decide +kernel

theorem part_lllllrlllrrrlllrrlrlrll : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cdcc6d86e639b06d36358e71c836763c88d66ab4d61b586d23669d8cf18d9b1b1b2736c363641ccd8ec71b631b334da4da71a736206b58d6b0da6d035b2e46e991b58e391ad5b23666cce71789b039c7380d5c6cc6ccd1b8d9cc366c1b8d668f46cd81ab4d8d63535a6d18e66cc6e341b334d4d59ac6a36669a6ccd3506ccd34d99a8d59ccc35a9ad06b356356a366399876334f19a36659ac366c669b35a33b11b362d366c5a0d9b169ce3346b39c586acd35668d59aad03666cc6cd06ce33998d9b31c6b4e0d99b26acd60d5a6c6ad1ab1acc365a9e3934d8d9a68733364d99e2731ab4e606ad4d5a80
  decide +kernel

theorem part_lllllrlllrrrlllrrlrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e38dc73721cdc0f38399b1d370e70f1c369b46b4c6cd6c361b8dc035d8b4d1ae6969ac1b3669668d9acd40d7338746b4d9c726d8ce4d81d8dac369b40d76873a8e6d06f0dc6e039b871a7334735c35b1ad0dc6cd839e1c39d86cd878c7306e39d0de0d8dce19a35b1b1acd1b636c36686d8de06cd8d4e6c6369c06b3635a359ab1ad4356a6d1ab535a06cb5399c9b1acd0d99a9ce2d398d5b0399b31ad81ad5a366cb50d66cb51acd65a836c6d61b58da80
  decide +kernel

theorem part_lllllrlllrrrlllrrlrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lllllrlllrrrlllrrlrlrll part_lllllrlllrrrlllrrlrlrlr

theorem part_lllllrlllrrrlllrrlrlrr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce39c3b331b960f31d1d38dc7361b30f306ccd63666cc3566b1ab35980e66c763a1d33cc7435a6b46cd680d5d8c6b935ac9ad9981ba4e9d4da80f91e1f2386dacc6d41cce63d381e38e70f53a0d69e606e3b0d9c35d1b8366c6d35b0d68d9c1b8e39b4780e71ce1ce39c1b36371c6c6b3839c6c74e39b0d66c035a6ad46cd8d6a1acd58d6a3566ab1ad40e5c9d94db06cb64ecb1b6581ad4d96c8357631ce370cdc71ad9c1c1acd5a3669ab50e5a6c6ad1aad35a356a06d3996d8c35a9b2d900
  decide +kernel

theorem part_lllllrlllrrrlllrrlrlr : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lllllrlllrrrlllrrlrlrl part_lllllrlllrrrlllrrlrlrr

theorem part_lllllrlllrrrlllrrlrl : start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrlllrrrlllrrlrll part_lllllrlllrrrlllrrlrlr
