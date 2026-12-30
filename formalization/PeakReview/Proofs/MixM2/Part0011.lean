module

public import PeakReview.Proofs.MixM2.Part0010

/-! Mixed root 2, leaves 193451 through 211269 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d8f61ec1e3878f0f691e03666c7371b86e3706e370dc6e06cd8d9b0d9a6cd806b636e3c371e0dc786e3c0d9b31b3601b4da363b3586e370dc6e0dc6e1b8dc0d9b1b346cd8d9b00d9c6c7a371b1b8d1b8dc371b06ab59a8078cd6c79c3b0d61d3ce1d86c1b4d8d8e71ce39c1b39c7381ad8b6439a6c6b9c7383ce39c0d6a01d8d6cc3c6b36360dc6e90e9b38e86d660e6696acd6626ccd8d9ac2da46e4d5ad146b35a2b59ab14d46d64d9b16b236a6ab435a731749accd66a29ad6a500d73393c71cc1cde3393978c383790ec6d5cb446d0d6f31d1b0d8de668f3398361bc40e65b31aab669a6a80
  decide +kernel

theorem part_llllllrlrlrrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6f63b079d81e3c0db1dc6e1ce1ccd9b0e701d3e3c398d9b1b01f47a06d9b1b361b9c6936696b348da6d06cda8d9b00f63b0e706f8cb4370f383734d3669a39b1b00
  decide +kernel

theorem part_llllllrlrlrrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrrrlrll part_llllllrlrlrrrrlrlr

theorem part_llllllrlrlrrrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad68f871cc7b0e39c0d69b46cd8c6cd9b1b361b36366c0d9b1ad36681ad8d58eacd9a6a1a1acd636698dccd366c7306b63a839c86cd8d8ecd86e370dc6e0dc6e1b8dc0d9b1b346b35a03671b1b71b1b8d1b8f0dc6c1ab5a0359ac6c766c371b87361b8dc371b81ad35a681ad8d8f1ab4dc69a881cd5b344d369365a5aa3ab661b3639c361ba46d5b344d1ad3a8d56cd24d94d696903d46d334db56b4469b4c3aa0
  decide +kernel

theorem part_llllllrlrlrrrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd3d871ec387b0f0f61f00d99b3631d9b1b361ce366c0ecd8d9b01ab63b38d9c39c6ce075a6b406cd8d9b18db36366c366c6cd81cd8d9b1b36039c74c766c6cd1b38d9b03ab5a01d8ee3c39c366c6c0df1e1cc6b4d039c66c6dc6e1b8dc1b8f0dc6e06cd98d9b01ab636e3c371e0f1c6e3c0d9a6cd801cd5ae0ead986cd39c360d9ba4366c74b99386cce46ce8d56b493650eb46cba741b86cd8d59b0d9b1b30d9d2d1ad8b5b1386ce36900f334e71cc1bcb4d73070da376a31a3795a1b86de334d78c383790365aa6cb725ca80
  decide +kernel

theorem part_llllllrlrlrrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llllllrlrlrrrrlrrl part_llllllrlrlrrrrlrrr

theorem part_llllllrlrlrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrrrlrl part_llllllrlrlrrrrlrr

theorem part_llllllrlrlrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrll part_llllllrlrlrrrrlr

theorem part_llllllrlrlrrrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b66b1b360f1d3878cd69b0e6c761b4d186d3a639c6c6cd86cd8d9b0cc1ce3b361d30e66d9a396606ab34d666835b361d3716936cb48d6c746b1b2e649b4e2d5a90d66a6cd362cd9a50ec9d91cd96936cb486cd56a8356a0e66c72d8d9b1b0e5b1b38c1d38e71d1ccc1b34d668d9b1b36074f0d5a6b4399b346d366c198d6d35a28d9a6cd19b3363666c29ad6a50e5b361cd8d8d631e3366c6cd851b33366c6c53a5ab58a0d6a1b34d66c9ac366ccd0d69ab58359ac6b366169b4da29b2b1ab58ad4c6b4d8b56a4d99635a6b45728d69a56a9aa10
  decide +kernel

theorem part_llllllrlrlrrrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7ce0f83e3878b947b1c3ce1e1b4d883e71ce079c3d1d3035b4d86cd61b8b534d58d9969a9ab03d8ec1e9c1dc38738d6c39c68ec9d91cc9d4e8e41e70f383ce1dc0f61d39987a39a81b668db0d66acd0367c39d1b2361ccf386e70c737181d98d6b34356a1b363b275919cea272c3c66c6cd8e71366c8d696683a7510
  decide +kernel

theorem part_llllllrlrlrrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrrrrlll part_llllllrlrlrrrrrllr

theorem part_llllllrlrlrrrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d8d6c4d8d6c6b986c6b4d9b0c6e2d90da73686cd98e1cda473366399b4366359ac6ccda1b23a6d472735a20dad49c731b59ad138e60d6b1acd6139669b68b4d1ad62e4d8d66b16d89b2c1d2acd356a559a1c8
  decide +kernel

theorem part_llllllrlrlrrrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b69b0d9b360d7386d36370366e1d86ce3706ce70f30d9b06ce366d0d6c6cd835a6cc35a69ccd1b3639c6c1b3580d6d361b336706cdc39c3b31ad68367386b874d03a71ab586e4da36c9b9439a6d1b4daa0d5a91ba6731b4e3a611acd62db29d1d31b53a36984dad366886d66b0d9b46cda1b39b06b36235b4e8e98da7474c30d5b4e8da70d9b473831b669b3440d59a6cb4d46b358d69ac1ab50d6c6ad89b391b398ec3670dc6359ac6b4d9871b621acd98d68d71b86c6cd8d0733635a6b4399ac6b4d682b669ab1b34d6614d669b335856ad4a35699ac6b4d4d615d4a6b52a399ad1b3585a6cd8d68a6cb934d58d69a9ab0ad66b3451ad34d6359a2b56694d5a95a06b4d66b08
  decide +kernel

theorem part_llllllrlrlrrrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrrrrlrll part_llllllrlrlrrrrrlrlr

theorem part_llllllrlrlrrrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cf4ec1ce8d6b1b35846f1b20f1c7cc6e83b8786d63688f4e874f30da6b440d669cb34c72b4d68d969ac683e19b1dc4eb6239ad13a74723b276645d3a21e70ee0e63b2751b4e2753a3647664ecd88e4ea759106b53566b20d6ce1add1b06b5356b21b33659a3669d4ea2e4d0e0
  decide +kernel

theorem part_llllllrlrlrrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrrrrlrl part_llllllrlrlrrrrrlrr

theorem part_llllllrlrlrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrrll part_llllllrlrlrrrrrlr

theorem part_llllllrlrlrrrrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cf65e21eb9907ad90f56a81f2c3b543f196d8879ace66880df1c1cb63a9dc39e0f873c0db1b61b636c01bce8366b46d99b360e7873c1cf0e781b636c36c6d801e8f43d8770f0d6b06cec3b873c1dc39e06cd8d97201d9b0d9763b0ecc0f2d399a1b3639c369a6b5603ad1ab9c741da8d9a7386cd80f3361ce3b0ecd34d81d68d9d1d580f1e1e3c1b398d6c2d9b1ad846d8db0db1b60d6996b63a21b36398b66c6a6cd8d9a1366c6cd86ce366c16acd58878e3c78365d323b19b6386ad4366c6cd85ad26b34d9a6b0a1e3c366c5b88ec6d86d86b4e8b690d95b3636626cd8d8b599b10f1e1e3c1d32d6c646d8e8db1d8356c8733639c2d56ac4d9b1ad1b3636685d200
  decide +kernel

theorem part_llllllrlrlrrrrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b37c8f63b0f41e3365b638ec7403e5c1f19e38399e61ce3639b0d680fc70fb1d807a3cb68764d74ce9800
  decide +kernel

theorem part_llllllrlrlrrrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrrrrrlll part_llllllrlrlrrrrrrllr

theorem part_llllllrlrlrrrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1bf27b9c3b00e0fb3583d8ec0f4781bb1f87878db0ec03f40dd8e5b0d9b0f1e1b370b711d8db0ec366c5ad21ad9b1ce139c6c5b34d6883b1e2d961b36ca00
  decide +kernel

theorem part_llllllrlrlrrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrrrll part_llllllrlrlrrrrrrlr

theorem part_llllllrlrlrrrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7f27983ae46d39c6d8dc1ab640df2b9903f1c781f1e1e3c0e67878f0e70f1b83a69d3601dd0f46d39c6d8d8600d9ed83d5839c3da1ed07c3e807cce7036738d1b4d9b1b360d9b31ce39c03da1b3998e738d9c1ad8e67300de741b35a36cce61ce39c39c7383b1d1ce807cce0d9ad1cd9b0dc6c738d8738e7003b3639c6c1b38d9b0d9b1ac7336366981d66cc366c6cd86ad6681d6c366cc6b6683c6cd98e06cd9b0d9b1ad0d96c9ab51b32d9a48da6b52ea41e71cc78e39c0e66c763b0738d9b1a8d9b3636680f334e71cc1b363a74366ac6b5980eb39986ce366c359a6ccd075a366c6cd86ad40d9b8732f191cd3a68d5b21acb5b13596ccc8d9b16cd89ab506cea35a4d96c96b2d99200
  decide +kernel

theorem part_llllllrlrlrrrrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1af67381eb4c1eb983d9b181ec3d83d687b00df186e718ee39c39ce06b9c73806f8e3a0d9ce31b3366c6cd83669b1ce39c01bb1f1c738e037c7072d8ea7639c3c7383a7473801e66c365cf0e783b3603cce639c7381ccd8f1e0e71ce1ce3706cec71b1ccd803b361b2e71b1d981d9b1ce360d9b1ce1b34d6366cd3500dc74e8e9d0738e70e71ce06acd696b48d9b16cd89ac1b3a7474e0e69cd1cce60e5c9b34b5b11b362d9b135a03ce361b2f4e8d8766c0766c365d9b0ecd01cbc5c8eb471b2e436732d46cb64d9960e71b1d8f0bc7611d3a3a7439c5ce21ad2d4d9c7385ccd9c2359b16cd626b4b5a400
  decide +kernel

theorem part_llllllrlrlrrrrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6fa3f0f83b072d96e636c3cc6e600f9c781f87878f80e678738f1c3c783b1cc6d8e600f47c4f7387603b9c3b072d96ce66c37336000
  decide +kernel

theorem part_llllllrlrlrrrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrrrrrl part_llllllrlrlrrrrrrrrr

theorem part_llllllrlrlrrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrrrrl part_llllllrlrlrrrrrrrr

theorem part_llllllrlrlrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrrrl part_llllllrlrlrrrrrrr

theorem part_llllllrlrlrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrrl part_llllllrlrlrrrrrr

theorem part_llllllrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrl part_llllllrlrlrrrrr

theorem part_llllllrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrrl part_llllllrlrlrrrr

theorem part_llllllrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrl part_llllllrlrlrrr

theorem part_llllllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrl part_llllllrlrlrr

theorem part_llllllrlrl : start.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llllllrlrll part_llllllrlrlr

theorem part_llllllrlrrllll : start.l.l.l.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x78f0e6356cd0e71b1b0e70e66c6a6cd89b0e669b331ce1aad530d5a8e66c66b49b1aacc6b2d4d8d44d6c69b34d1cd3986b4d686cd36635a6c35a1ccb99365b235a6b4365a9b3351869b2da4d6c8d5a35a9ad1365b326cb991ab51ad935a88c6d8e3663669cc6b0d6c9b474c6ccd4d99b230d3599a9acd89b2d33535a6ad1186ad61ab535a2d5a4d66ad168cd9a56ca4d66c5ad26ad3968ba469acad69488
  decide +kernel

theorem part_llllllrlrrlllr : start.l.l.l.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73634d9b1cd835b1b38d86d8da73606cd8d66c39b46cd80d9a6cd686ccd9b0d9b1cd8da0d6c6d3366036cd8d68e6c9cd9874d936a0db1b1ad636681b366b1ad1acd668d66ad01b66c6d9363661acd668366cda6c03b1cf0d8d99ce36076366c6ce1b361acd35a6b1b3601f1d61b8738e361d3ac3a74399b00d6c669ac759689b4d636a6cb64363b1d6139b5319b48d69b61b4c6cd35a6b0cd69ab511d59680d9b1ad366cc36b41b336c61b5a9ad0e636c61e399b1b346cd9ac0e6b36360f38d8d68e641ab5356a6b35380
  decide +kernel

theorem part_llllllrlrrlll : start.l.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llllllrlrrllll part_llllllrlrrlllr

theorem part_llllllrlrrllrll : start.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b636c35a6b4367386cd86b4d6839d1ad361ad8d6c35a6c0f2639c738d86b61ad935a1b3635a6c366c6cd8359ac1ccd935a8d6a6d0d9b1b4c6cd8d9a1ad35a0730da6c6c6cd8d8e61d3634d9b1ad1b074c6cd34d9b86c6cc35a6c6c6ccd9a35a3660e60d696b26b2d90d9b1b366c1b46d366c31ad8d9ad0d8db446ac6cd8d98d99ac33669ad13666a6ccd916d35a234733668d9b0d8d69b1b63618d9b31b3586c6cd4d9b230d969a8d66c6cc69acd89b3364d99b2335a6b446b0750
  decide +kernel

theorem part_llllllrlrrllrlr : start.l.l.l.l.l.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b398d99b30db1b1ad386ce70d9b0d69b0356cd8d89b59c43666cc6cdc370d69b06ccd639c6d87386b3606b664dad20d9b346b4d9a68753b21b35a3666d8369d9035a5b49b2d90d9a6c6b4c6cd8e66c35a366c6cd861ab4d62d66b1359ac5d21b333671cc68d96b36235a5a6a1acd9c6c6c359b3398c36696cd26b34b5a90d9a66b31ab4d606ad60
  decide +kernel

theorem part_llllllrlrrllrl : start.l.l.l.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llllllrlrrllrll part_llllllrlrrllrlr

theorem part_llllllrlrrllrr : start.l.l.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c371359cccd91b4cd1db26d90ead40ec6c9ad6363d1d1c839c7387371b0d9d36683671b6366c1ce3639b35a01b9b0dcd839b36c1e366d80d9b661b8d8d9b1b38d81b36cd0db61b361b36c366c6ce00739b0cdb18e6cd87627630db1b3619b9c26d8d9b0e4ecd843c6736730d9d8ec0db479c06b64d68d8da6c63696b49b2d91ad1ad9396c8c1b939c7386ce60e9ccd8ec0d66c66cd89b2d9365c8cd96c9ad101b36c71ad3b0d837361b878e6d83c7606cdad0d6cc6ce706ce8d69b340e71cd68d980d66b1b3586e58d9c5a6d35a2d0e6b49c74ad69600
  decide +kernel

theorem part_llllllrlrrllr : start.l.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llllllrlrrllrl part_llllllrlrrllrr

theorem part_llllllrlrrll : start.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llllllrlrrlll part_llllllrlrrllr

theorem part_llllllrlrrlrlll : start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b62d39636b1b5169cda8b0d6c6cd871b589b35a3391d3366c33536b46b5a686c69ca0d59acc3a4
  decide +kernel

theorem part_llllllrlrrlrllrl : start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d3959cac6ace542
  decide +kernel

theorem part_llllllrlrrlrllrr : start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccd9c3671b360d9b360d6c6b35870da6b9873686cd6c30d9b1e3b0d8ce9d198e9e61b85d3ac321ad35a3b1c6e39c1d8e361b3606d5a8d69ab21acd95a9cad0d5a738cd360e1cce65e29e2d0d69c74e8e743a7470e71e8c3436ac6b35a4366ad351acdc5a72c61c0d9b1ad35a1ad35a366c1ad356a35a66cc1b34d9a8d9ac6cd0d9ad06ccd69d0d69b46cd8d0d66ad1ad2d9b10d9ac6b34d698735a06cd9b0d9366c6ad4d6a86cd8d69b5036a6a6cd0dad1a6cd68d9ad06c8d9b1e38e9c3b1c6e0e7474ea1d3a3c06cce63cc761b2e99cc1e70e399cc6c81cce6598d9ab306b4e59cb0d9b1b39635a835a1ace719c9ce8b43669d336668d9ac0d6b1ad839b6440d5c9c6b31ab5a938d660
  decide +kernel

theorem part_llllllrlrrlrllr : start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llllllrlrrlrllrl part_llllllrlrrlrllrr

theorem part_llllllrlrrlrll : start.l.l.l.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llllllrlrrlrlll part_llllllrlrrlrllr

theorem part_llllllrlrrlrlr : start.l.l.l.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3635366366c6cd86cd8da6c1ad35b03666c6cd6359b30ec0d674e1b3b06b4e69b4399d5681ce369ac1ad8d70d9b346ce8370366738733a1b34d6c6c1b363670d9b360766b46b583a8eb63618366c6cc6ce36705ad2d93696a26b4d9a2d5a6ad11b363668b56a4d9a5a1ce3639c2d69b13669ad16ad3562366696a9ad2d035a69acd58d613665acd9a26b91d363a6c2d91ad8dc370d6c4eb19a1ad2ad5358d6566a9b0748
  decide +kernel

theorem part_llllllrlrrlrl : start.l.l.l.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llllllrlrrlrll part_llllllrlrrlrlr

theorem part_llllllrlrrlrrl : start.l.l.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7a366b60ba6b61c4e5ca35a72d986cd6686b4d66b0e1e8f439b461a3a761b63686d6366b439b41ba6d0e9ad86da0731ccd66c39c6b4da0d9b26cb660d69b346cd8d66c1b4d68369ae986b5365b21ad8d66b436b40e983669ad1e333963ad169d8b04dc569ad1b5a2d3589d36c38f137458d4d9ac6cd9a1c6da26d68ce46875a6b08
  decide +kernel

theorem part_llllllrlrrlrrr : start.l.l.l.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b9c3673836c6cd82dad1b366c1b1acd623b1b986d8d9b05b58d9b34370c366c6cd86cd8d9b06cd8d986b4d9b0d6c6cd839c1ce366c366c6cd60d9ac6cd0d9a6b346cd8d66b06d81b59a93836c6c6d8d86d8db0d9b06e636c36c6d90db46cd686cda06cb66c6cd84dacd621b3636c3666c35a6c6cd83671b361ce366b41b364d96a1b366c35a6cd8369ac0d9b16cd36689ad66b10366c6cd1b2d3c5a3a59d62c13b1ad866b49ce29d36c2ce51b35a366b43366d84d9ac6cd9a16d88d586d8da38e6c63b1ad871cda23569ad16b49ab52c366c6c6cc6cda366d838da6cd846ad4b4d41ad69ad08
  decide +kernel

theorem part_llllllrlrrlrr : start.l.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llllllrlrrlrrl part_llllllrlrrlrrr

theorem part_llllllrlrrlr : start.l.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llllllrlrrlrl part_llllllrlrrlrr

theorem part_llllllrlrrl : start.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llllllrlrrll part_llllllrlrrlr

theorem part_llllllrlrrrllll : start.l.l.l.l.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1bb4768768ed03a9d4753a8366d8dacc3c6d074ea39d40dce361d3a3a741b9c6c39d474e80ee7a1b81bc8d7906b67393c71b361e360e6b63903c678e399d388ec878cd9b6474079e1b8373d0f074dd350e6e68078f0e7835b4d86d986d9b0db303c6c758da1b39a6c1e9b30f3606d58da36b1b40dc9cb91ad34d98da69b306b63a3669b0d9b1cc6cd360d669b34d40dad35a31c369cda1cda1b4d58db1b06b698e65a6cc36b46b35839a6c1cb93972356b26b590d669b2d36346b34d5a69a1ad35a075a4c399d8ec39c1db0ed0f1e0e9c73072f139c369b1b346cd8d9a0e6c6d31b3986cdb1c367306cd353669ac06d69b1ad438738ce66c3b1c7386cd0d727391ab64d9a1ad359a68da6cd0d5a6b03ac980
  decide +kernel

theorem part_llllllrlrrrlllr : start.l.l.l.l.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6f38d83799b03637f43066ec761ce0f985d38e703999ad99b07334e63b4761ce1b2d3580d74e398768ec3366c1ace666a359ccd8e63039c6b396b35681ce36b300
  decide +kernel

theorem part_llllllrlrrrlll : start.l.l.l.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llllllrlrrrllll part_llllllrlrrrlllr
