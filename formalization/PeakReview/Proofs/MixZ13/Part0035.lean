module

public import PeakReview.Proofs.MixZ13.Part0034

/-! Mixed root zero, proposed leaf ranks 12688998 through 12711353. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrrrlrrrllllrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7a33d18d78c39d1d3c839b61b58d9b30736c1b70dce0e6e06b635a35b1ad0d9ac6ad8d9a0e9d1e4e80d9c71acc73663b235a707338d98e9b61c6cb4d81acd8d672c1b34cd999cb1b0d9c6d36358366c6b35981b2e71b31ce3646e3639c6cc1b3580f1727339874ce9a1b35b360d9b1b3472d0db361b9c1b38d9c360db1b3671b074db343666cd1cce603575386cbc9c1b9c359d4e035b1ad1d31ad98d9a35b1ad074cf27406d98f2358f26639b38d87646cb64e5c86d69c3b239726b40d99acd836719b331b472b531b363663669a395a366c6c731b3631cad41acd99a0dc5ce3939639c6cc738d90d9b00
  decide +kernel

theorem part_llllllrrrlrrrllllrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ba4dc8ec6762399ce8366b1b361b3366c370d9b06d70d9b0d66cb61b38e3606cb9c365cc37386ae9c06d363698d6c6b46b4d68399d380d999b31ad3a34d7271a1ad366c1ad33698d699ab530d66cd072e672729ce39399c86b60359d8cd1d1ae70d8d98d99a35b361ae70738e70d86e9d0d8d9835c9d1b8ba635c8356b4cc6b606b39c668ea359ad3347435b3958e80
  decide +kernel

theorem part_llllllrrrlrrrllllr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llllllrrrlrrrllllrl part_llllllrrrlrrrllllrr

theorem part_llllllrrrlrrrllll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llllllrrrlrrrlllll part_llllllrrrlrrrllllr

theorem part_llllllrrrlrrrlllr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b99a72b61ad83d2374bc63c5e88e71ce07999cce46b9038
  decide +kernel

theorem part_llllllrrrlrrrlll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llllllrrrlrrrllll part_llllllrrrlrrrlllr

theorem part_llllllrrrlrrrllrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x752cd6cc5ab6688f4a36c6a8d669cb93c8d8dc9986d61ad395a66acc36c1b36359b0d6c366c6b4cd986b60752b59ad1c6b5a381ad662f2935b316b36688d5d4a0
  decide +kernel

theorem part_llllllrrrlrrrllrlrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e3937c1b0dc5a72ee1ba4370378f05c9b3a70d6e30d6f0d07a52b9c69ad8d8d9c1e51d620ee1db06e1ec3d839e0738d8d8e9b6473c874e06b636ce0d6c6b67035c74726ce368e66c0db3a1cd9c6b6075a5d883a7474e86b670db0d6ce1b60735b38359d873839ad9c1b38d6c3671b600d9726cb6471b31ace3671c3666c8d9726cb90d749ada46b940356a9cce712d9b46c6c46d8d53672c5b58dac39c3621b5a36b541b5636ac31adb622e4dc6ae36c1b63671b41db16c86d36b4e0e0d5cb33390f2c5738ce71b1b30e8eb638e447940
  decide +kernel

theorem part_llllllrrrlrrrllrlrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e8e79839b6d0399cc78f6036cd86d9c1cb9365b21dc37383b90735b360dad60d9b46ce1b363671c0db361b8e46d9b0e71ad8e00d69ae61ccec70f8c1b3974c1b38cd9c68e8e56d8ce44db19b70e1ab5986cd8d8e66d1ae0d5b280de61ba1b5ad0db606ccf61e81b670e4e5b26b90e9a6e4f20db61b1b8e670da876c35b6239b6406ba635d30f27474e86b70e35b1b603674e3a703671a9b33472b586d8b64d96c8e572c1d8e3b18d666b0e66c6b61ad8d61b2d365a00ee31749d33cc743a35b6370472b6d2d179486e9748ea1ada36c36c6e0e56cb439c6e386e39c7079720f31d1d3a1b8cd986cda35b836c6b70371c69b8e36603666a6cb935a3397272e460d699ab66626b633c66d8c741cb4d699d300
  decide +kernel

theorem part_llllllrrrlrrrllrlrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llllllrrrlrrrllrlrll part_llllllrrrlrrrllrlrlr

theorem part_llllllrrrlrrrllrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6be1a3a3d1cdb21f0395b936c8e3d10ee315cce9c3a3b8c47b297483d86d91e36c87339e41b5b3836b436cd1b6681b4cd8db2789b1d34d06b6370d6c6e0e56cb4359c726cce371c1e5a0f27474e86d8cdc61ad6c36c35b86b60d9c6738e36603699c9b2d3968e3969cb9180e719a758b4d9726ad91c6b5c88d5ad0d5d4bca475035d26ba46d473a58c6e2e761c356b2372e9172738d9c366c6ce3683b4b90d6db111ab65a06ad53725b348d5aa6b712d699b10e6e836ac6d5863ca50
  decide +kernel

theorem part_llllllrrrlrrrllrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llllllrrrlrrrllrlrl part_llllllrrrlrrrllrlrr

theorem part_llllllrrrlrrrllrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llllllrrrlrrrllrll part_llllllrrrlrrrllrlr

theorem part_llllllrrrlrrrllrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e9dc46b935b23836b4d6a3719d3a3707603cae94d870f647d0d939bb21b839c71b9c3b839c1adb47407a3731d873c1b5a3c37361db01ce34f1c730d99b4da369d006ecc6731b62ed38706b4da720de2e7870eb2035b86a75b4c35a8e36d626d6b4439e47a40
  decide +kernel

theorem part_llllllrrrlrrrllr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llllllrrrlrrrllrl part_llllllrrrlrrrllrr

theorem part_llllllrrrlrrrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llllllrrrlrrrlll part_llllllrrrlrrrllr

theorem part_llllllrrrlrrrlrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e4e2dad1d1b5a3b06ba36374741b49b335a6a6b50d9b1ab536a0e9d03ad35a33a7910e99d8e1ad16d9a3a3b1c3b1d1e3836731b0d9a6b346b4d686ce718d699b30d69b3341ad35a369ad0d7331accd1b4d5a06cd9c367301ae5c9cb91c9b4cd6b470da66d68e83a700da6b1ce36a70d8e1d3c946acd63ad1b586d5a36b41ad86b835a733ac70dc380
  decide +kernel

theorem part_llllllrrrlrrrlrrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f1b66c1b636b4d81cdb606dc3a6e0e6e03a667326d8ce61ad9b0d6cd0d6ccd86b999b0397272e40f66c36b439c3ac6d9b073c0ecc7873874ea39c074cec63a66d98e83a674c0f8bc46ba9b360db4d9b183761b6b03a6d51b607d87a1c9e3c3436ce661d86d9ac3b074d36680
  decide +kernel

theorem part_llllllrrrlrrrlrrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7c6e61bc8737381e36b360db1cd69e039b6b00e719ce361ce34e71b0768dcc3c7836d6878ec0eb1b58763a1b6b439c0d669ad1a6cd8da366c39b89ad06cd63668d9b1b0d9a6c6cd86ce66366c00eb93e1e871d8dcd839c06e8d6c9d473339c6356d8d8e403e2f11e3c3c4f1e1e236d1b366c781b6cd8366d1ccc1b598db335a06d8d9ce360db586b5a360db1b5ad007e19c9eb43e0e4356a78e37868ced1ad9b06c39c6e70d8738758dac39c00
  decide +kernel

theorem part_llllllrrrlrrrlrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llllllrrrlrrrlrrll part_llllllrrrlrrrlrrlr

theorem part_llllllrrrlrrrlrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llllllrrrlrrrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llllllrrrlrrrlrrl part_llllllrrrlrrrlrrr

theorem part_llllllrrrlrrrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllrrrlrrrlrl part_llllllrrrlrrrlrr

theorem part_llllllrrrlrrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llllllrrrlrrrll part_llllllrrrlrrrlr

theorem part_llllllrrrlrrrrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d9ad3686c374d8e7236780dd33706d5ca6b91cd80dc35b471b361ce783c36e1c3a71b4c738e7073a39d01b358d66b0d6c6b60d9c6cc6cdc706b4d9b03b363b0d9b01b937235b630d9b0f1b61b6366c1ce6d81b70d74e0f1b701b4d35a6b0da69ad3583a74793a036666ce31accd9c686cd8d9b06d33698d99b4c366c6b6072dc6a738e46e3639c6c86cd80798f3639c36d839c6e036c71ad8d9b076c2d9b1b33607a5b3680da71ce39c1ce38dc70d9c6cd8738d9b0793c8e9d01acd99a8d9b34366c6cd60dc71b31ce371c1b36366c0d738dc6b0d73c0d66b401cb939722d96d89b2397272e46c6ce2db1390e5c9cb91b1ad8b66c4d6c472e4e5d23639b19b3626c80
  decide +kernel

theorem part_llllllrrrlrrrrlrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b363666cc3635a6b46c366c6cd86e1b36366c368395b362d90d69b361c6ad68e1b34d9b0d8d69b361b075b1720d671b1ace346cd358d969ac6cc1b35a1ad98d9acc366b41acd6359ad0d8d9ac6cd86cd81ad35a38e4d69ad1c6cd886cccd98d96c9cb46c6cb64e5c8d8366b4399c9ab4ce56b186b5a0d66c72d39686cd86b3663599acc366c0dad1c726b4d68e366b4700
  decide +kernel

theorem part_llllllrrrlrrrrlrlrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7669cb61d3a3a63c67306b359d33603ccd698d9b303b34d99b34366cd60771b1b38e1b366c036d19d2e9366b4c1cb6c1b5a38d66ac6cd60f16b4e5a03673398761d8ec3b1d8399c69ae350db1ada1cd6c1b638e4d96c83a71cc770e3b1c1d8f30e790d6d86e1ad8d6c01b638e5cc746e33718e86b4d68e99d31ad01b3668e8dc69ab361b5c34d96c9ad06ccd9b0dd19ae38d80e6c71b36358d99b1ab4366b1ccd8d6806d335d8c6366b4e83ca5e526ad58ce56cb1835a6d1b5a0d66b47638e98d5b06cd672d81b333598d999b2cd8c1cb5a639b30d69ad00
  decide +kernel

theorem part_llllllrrrlrrrrlrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cdcc6e9836c359a6b1ab61b2d9365c8ec1d8ce6356c36c7878e1b2b6580dad1c74ce98e99ad30366e636c1b61b33635a69b30d99ac6cd36606cd6d0f0d99ad31b8e35a603a5d272da46b4d686e386b335a63666b4c366c6b3583969ce46d35a0371b878cec707c2dd61e341cce98e74763ac06b935b238dc9b91c35c6b86e35c1cae5c86dc4db88e572e406d335d318d9b4e83a99d49ab53356cb181ce3b1c730f61cd707b0da8366c73b0dd037269b1d34e1b53935a70db2789b380d6c6b61d38e9c356b06cd69cce606b4e359b18d66c6b1cb358d68074adc97523a8ea4d59ac71cae5a31ccd8e8d71a6ad1d41ad359b06b4d74c359ad00
  decide +kernel

theorem part_llllllrrrlrrrrlrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llllllrrrlrrrrlrlrl part_llllllrrrlrrrrlrlrr

theorem part_llllllrrrlrrrrlrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrrrlrrrrlrll part_llllllrrrlrrrrlrlr

theorem part_llllllrrrlrrrrlrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7366ad435b438da5b62766c43ad586d45ba4ed88359b46ad3568e56a72b50731b61b35a2d69b361c365b4d621b4d69ad1ab535a0d69b436c35ad16b4d68e1b2d66b4700
  decide +kernel

theorem part_llllllrrrlrrrrlrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x75a367386cd8738dc9b439c730f471b536878db239b403ace1e3c3c740d731b363666b07370ce7c18d9d1e3d0e835a72b8cd906cd8e71b360e71b31ce3661b36639c6cd81b36359ac039b8e39c4e5b1ce1da3b0e701bb23c9d1cbe18f886b9c07669ad365c835b1b51cce639723c6d1ce1cda39b03666cd803b346bd1e387361ba6a36d074cd8e761b806ce36c399c9cb47368e7439b91cc0d9b4dcc1d86acb598e5a5ad23999b346b8e2d9a807e2e4d720d9b1ad4e5a1b36c6c3a359ac6ccd998072b59b1ce39c0e715b9b236d90ec760dad9c1b61b66d0db601e4e74c3a6ec435cc7a39d40db1d86cae5356a8d729ae500d5ad397306abb178c78bc43731b61b9a8db06ccdd1e06ce366c35a6c6b4d800
  decide +kernel

theorem part_llllllrrrlrrrrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llllllrrrlrrrrlrrl part_llllllrrrlrrrrlrrr

theorem part_llllllrrrlrrrrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llllllrrrlrrrrlrl part_llllllrrrlrrrrlrr

theorem part_llllllrrrlrrrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llllllrrrlrrrrll part_llllllrrrlrrrrlr

theorem part_llllllrrrlrrrrrll : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b9368e9d874ec1b1b0e572e4753a8eb1d68368dc0d9b1cda3a6d0d8dad06b93636b1d686d8dad06cd86d40
  decide +kernel

theorem part_llllllrrrlrrrrrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x736369d1d936cc1b0e35b31b361b53666c1b639c36cc74d81ada356d836c6db01b3359ac361ad358d69a8d9a6b1b334d9a0d66c6b4d61acd8d69ac0d9b361b39c035a74cea743685b4d99a35b34366cd986cd9ce30395d1ab686cdb0d7580d9b31b0d5a9ab51ad35a35a6b06ad4da8d69ad1ad35a06b635b00d9b1d98db30dc6d9836c1a738f1ce0d730db1b61b0d71ae1ae35c1b37039a6c6ccd6366873363a6c7306cd8d69ac3669b4d81b3635a6ad0e71ce806da8ed0db661d839a368da76361ce6cc1ce375a06dc37360d9b81ae38d5d1ae0dc86b3364d668d99a6ccd0dcc6cc7361b34d9b18d66b03569b346ad359a1b639a35ccc6cd80d9b1ad361ce39c00
  decide +kernel

theorem part_llllllrrrlrrrrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llllllrrrlrrrrrll part_llllllrrrlrrrrrlr

theorem part_llllllrrrlrrrrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5a728af2ae719ce306f1b586ec366c1d8db581cdc3673839ba074da36b1ad0e73b039b46d8db0739d801bcdb30db5a0e760e6d61b6c1cec0395ca73a3c39d8781ce3b1b0e760e6d61cdb0399ce1cec1bb0e740d6c6cd1ace3636686d8db0db31b33606b6366c3666c6cd836c6d86d6366c0079c66e31e337183763760e783c6e1ce0e9d8dacc1ce874e9b583700764dce63a7360dc6e0e746c0f4d70dc1ab9d878738e0e9b361d3666c1d39c35b36074e8e9b403cd8d8e46d96e3760db06ce00
  decide +kernel

theorem part_llllllrrrlrrrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llllllrrrlrrrrrl part_llllllrrrlrrrrrr

theorem part_llllllrrrlrrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llllllrrrlrrrrl part_llllllrrrlrrrrr

theorem part_llllllrrrlrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_llllllrrrlrrrl part_llllllrrrlrrrr

theorem part_llllllrrrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llllllrrrlrrl part_llllllrrrlrrr

theorem part_llllllrrrlr : start.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llllllrrrlrl part_llllllrrrlrr

theorem part_llllllrrrl : start.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llllllrrrll part_llllllrrrlr

theorem part_llllllrrrrlll : start.l.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5a2b66b4533695b6298d699b1ad35a3a61c69ad3398d69ad1ad30da391b2b6b146cd8ad674cd16395b62838da4d66b459acd9a2c72b651ad8ad6c58e57286ccd6359a6cc38e4d9b1b3616d236b15b358b0d69acd85a6b3668b91ad8ad6c506c6d623b51ad15b97228ea6a9aab956a86ae94ea3615b2b694e8d35ac56cd8b474ada51d4c38e91aab95636c715ca9b6362b950d9b50ccdd1d2d850
  decide +kernel

theorem part_llllllrrrrllr : start.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7aa3ca5cd42b729749b62b6c538e56ca6172356a9ce2ad9c56874d56a866728f1c55b636c2c9ad35b0d9b42e71394d69b361ad366c19ce2738a1caaf1c54e6c6c56a9b368e6c2d39c5069a73ca58a6cd68e6c2cd4d9ad1b36199a8d9ac6b35a1ad8d9b0731ca7a3b429ad35a35a6b43669b360db1c394dad4735a160db1c56a6d8e2b51b35b0d9b0b36c7614d9b346cd8699cd8db0a0f1e0e713d47a850
  decide +kernel

theorem part_llllllrrrrll : start.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llllllrrrrlll part_llllllrrrrllr

theorem part_llllllrrrrlrlll : start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1bc9d0cd5ac9ad46b53a86b4e8d6a740d369c6d2d731365b486d386cd8cd9b18d96b236667336346b2d998356a6b51acb6698d5acc068ed85d2e9a8e8675c9d0b5a9c6ad4d686b4b5a9b40d0f4c6b95ca6b90738e4789b4cd96ccd8c6ad9c60ea74764e99ca0d726b91ad4ea3a740d1e63b8c68e6dd0c3b9386b9731b41b4da3a674d5a81d8872b5ad19c8e56936ab546d6867389d4a6cd636c3369c4f1435a72e471b626cce63666cc3635b11ad946b6358b9a4e5a6cce61c6d236c71729cd8a0f1cb40
  decide +kernel

theorem part_llllllrrrrlrllrl : start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d9c3ae6383d0db538d5b638c6d41cb7271b8cd9397207b380e793c8e0e71ce1ad86cc6cd366c730d8738e70db0d98da66c6cda3661ad81b3393671b383636b135a71ad31ce36366d06cd686b35a381b34d93635c939b1c6ce1b361b33663a0daad51b335aa19cd26b4ccd9b1ad383ac3a41b66c6d1cc6b0db36366c366c3660d9b1c69b34d99b0e1b39c38e6366731b33661b0356a9ad365c9a1b363634d6c4e71ad87386cc6b3998c06d93c8ea636b646d91b380
  decide +kernel

theorem part_llllllrrrrlrllrr : start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79373c8ce6ea86c0e35c9b1ad9356872e4da3569ccce41b3636c356c9ad43b274b51d41cc73398d68d96c6b4356d31ad1ad8d83a7474e86cd86ccd98d96c86cd8ce5a74cd1d2d3a6721b0d99b38c365b4c72d903986d6635b2d360e5ad351ad34d5a6ad0398d69b2d6986b535a67486c0
  decide +kernel

theorem part_llllllrrrrlrllr : start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllrrrrlrllrl part_llllllrrrrlrllrr

theorem part_llllllrrrrlrll : start.l.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llllllrrrrlrlll part_llllllrrrrlrllr

theorem part_llllllrrrrlrlrl : start.l.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b62d74ad8636ce15d8bb686235c99d93b4e18e872e9c1cadb1c63395b638c6399b16ce370c746d39a3634da6cd1b61b235ca06e0
  decide +kernel

theorem part_llllllrrrrlrlrr : start.l.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x78b666ad4d999b321b4e3665b326cccd9c60738d6a7346d60789b36356a6ccb6439726c6ccb64d9c66ccc0e71ab39748db0398765b26c3b3366360d6ad4d5ca1cb56a6ad9980db18db2e4d86b65b26b41b3569ab4369c6ad4d996c81e3c039d33c9a17335a66b4c6b4cd69ad035b60d99accd69b0d666b3581cb66b035a6d86cd686c9ad8d9b0d69ad0e670366b471ad33a635a6b46b4e81b3686cd68e35a6b1b386b4d68d69ac0e66cd81d2e935a6cc35ad0d935a66b4c6b4d9ad06b4d686cd8e03b35a346cc766c6c3671c1ad69ad839c399ad399a1b3681da6d1b4da1b43ac3acda6c387660db19ad3566b4c1ad86d8cd9a6cd660d9b401b62d6b89d43699b2e64e6c80
  decide +kernel

theorem part_llllllrrrrlrlr : start.l.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llllllrrrrlrlrl part_llllllrrrrlrlrr

theorem part_llllllrrrrlrl : start.l.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llllllrrrrlrll part_llllllrrrrlrlr

theorem part_llllllrrrrlrrlll : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3b27434da71a335c9ae46b3374e869b1a3599b8e9d0d398d06cb5698d6b4c35b27641ad35c8d6a6b51d3a068dd3a1cea8738d19ae4dc8d65ba7434e718d1acb669b1a0d6b4c6b5a61d93b20d726b91ad4d6a3a740d0e715738b49b355aa366ab54339c4d4d9ad1b355a19b3689a872ab9c5a4d9aad51b355aa19ce26a6cd568d9ad0cda6d135073c0
  decide +kernel

theorem part_llllllrrrrlrrllrl : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d38d6c9ad90e4d9a66cd8c6b2d9a61ae64d6c86ad4d6a356ccc6ad9034d75a7426b91ad62f4e85ad935c8e9d0e974e818d6c5e92e99d3a1c306b93686ba638d98d3671ad8d6876706b63686c399b1a6ba70e398d0d5a6c69ab58d6a39c35a7468e65a3661b3634e9d1d31cb1ac6cc0e65b326ae646cd8ce719c6c70d999b36301c8
  decide +kernel

theorem part_llllllrrrrlrrllrr : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4da35b26b64370d9b19ce3938d9a361b3633666b1a1ab666356ccc1b2d9935732356b31ab5980d3d3a175a6b4272eb4d6846ba745a2f4e85ad35a39d0e6c6e04d6b17a742d6a6b6474e874e8e9d0341e4f21b3635b1ad83b360d9b1b30e6366c6cd8d9ac1d9b41b36366c1cb4e0d671ad35a1e741b363586c6cd8d66b1acd83ad360d9b1b60e60e717389ac69b35b0dc366e18e5a359874e8b94d634d6c6ad61ce1ad8d6c386cb91acc0d9b1c5b358f309b32db1c46cb36339b199ad1c359b19b368ce35a380730
  decide +kernel

theorem part_llllllrrrrlrrllr : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llllllrrrrlrrllrl part_llllllrrrrlrrllrr

theorem part_llllllrrrrlrrll : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llllllrrrrlrrlll part_llllllrrrrlrrllr

theorem part_llllllrrrrlrrlrll : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e56ad533a474748d536aae7151b55ce2a19a5d39c5a5b2c8e738b4b5a4337130d69c72738da36741d61ad626b6356a35a70e71ad1b8d68359b360d66cd1c1d4ad5b53391c7486d5aa39a8cd395ada31d4748e738b4b5a46d696a867389d2839e4b0
  decide +kernel

theorem part_llllllrrrrlrrlrlr : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74cf26d0d9c73b0e8e4f14e7471ba380db1c764f21ad8f2a0fa13999d66c39738386f186cd8ccd99b386b998d6b0d6a6d41b39c61ad0d966ce369d0d8d681b58da8ea72c1cd38dae4d68738ec7609b8e5ce20da67670dcc4e71b40d5a99b2d9a6356b4c35ac9ad643a74635b26b64764ec874b0d61ab5335ac9ad4764ec874e31ad935a8ec9d4361b0365cb2d4c6ad96a61e4f206ce0ecd86ea6c1d99b8c6c3671ae4e3c93666e8e01bcc3e072d5cb98cd1ad60e6b97941bc1b33369d1d4e874e8ea741b346c3665cba70e9c74e83668d0365ccce586d99368ea6b938d9037860
  decide +kernel

theorem part_llllllrrrrlrrlrl : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llllllrrrrlrrlrll part_llllllrrrrlrrlrlr

theorem part_llllllrrrrlrrlrrllll : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72e53ce0
  decide +kernel

theorem part_llllllrrrrlrrlrrlllrl : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9c2db1b46d8d84dad9c2396b4d85b3a70d9b0d9cc6cd8346d38da71b3636c10d72e49e474b6c71b8e135b6620e6674e3472ce586c6b4d8d35a6b4730d9b1a6b4da34361b4d8cd5ca6ae51b03a9d1d3a1a74e8e9d0d1b1b335a6c6c3666cd8d0d96cc6cb660d6b49ad691d3a0d96cc9b2e646cb66356cc1ad64d6c8e9d0367074e8cd3a59a38d96cc6b46b64d686b64da3a741ab64d6a35a9d0d6c9d91d3a06c1ab52d69ad19a6d368d8d1b0d5a5b32d39968d80
  decide +kernel

theorem part_llllllrrrrlrrlrrlllrr : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b335a6c3671ad360da71ad935a1ad98d68d6cc6b640e6356b361ce335b1ad06cd3671b0d99b31ad1b33635a073a0da9b2d721a6d93666b30d835997389ad334d69d186c6ccb66c4d66c69ad358d0d86b6a3366ad46c0e5c99d4e8e9d0d1b1b34d66c3666b346b61ab58d68399a6b5368e70356c1cb634cd671ad361cce46b41d4b55b38a70e5ae54c0
  decide +kernel

theorem part_llllllrrrrlrrlrrlllr : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llllllrrrrlrrlrrlllrl part_llllllrrrrlrrlrrlllrr

theorem part_llllllrrrrlrrlrrlll : start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrrrrlrrlrrllll part_llllllrrrrlrrlrrlllr
