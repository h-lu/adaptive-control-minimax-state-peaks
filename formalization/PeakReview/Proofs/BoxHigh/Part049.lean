module

public import PeakReview.Proofs.BoxHigh.Part048

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7717 leaves, numbered 379764 through 387480 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x74f37839ec03cf983706e3c3b86c9ae3691d3b0eb61b38c03dc781f1c399bb383e387336a0f9874ed39b000f874c737606ad3659cb06acd4dc9b2c3878d9371723ae1ccc6b68db10dad0d672cd11cde7037a0e726b8b1d8dc4e671b483b1b26b8e4798d70ed86b886ad5a0f31da1da730e678706ecdc0ee3c1e38d6b4072cd4d9cd169b52c1ad8b3658e7871b49ace68b90d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e38f8e1ccd9e3646f0ec6a06b770798d707a375b00e6ed81cde701b2d36963b1b49b38ce4074fa376839bce00f37c7037b01bd0f0ece1ce387336a356d11e635b683b4e6c1cd8dc3800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrrlrllrl pass_llllrrrrrrllrlrlrrlrrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrrlrlll pass_llllrrrrrrllrlrlrrlrrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ec3a7839bb80e59a6ad36960d59cb1e364dc5a1b43b46e2738e36479c399c35ab686ce68c1ab96686b4da59cb0e0e7cc1b876364e71c723ce1cce1adb0d6d10770e6635b1b48e9da1da6c36787035a6cb35074eb683cd3706e3c36a0ddc781f1c399ad366c036d166cb1cd370e369359b345c8369b1c726d68b1e38dac356b44d9a7361c6d21b580e59a6ad5a2d36960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7c70d9bc3b1b23d874f00d7cc3a7b039bb3c01cdd9c0e7cc0d71b26b62d1d6c36718f1c6c6d6203a79bae073e601e7e306e0dc7879c399b50d6b4e686d39b0e0e9da736079b1ce0dc786b5a003a678d91bc3b87321ab95a1ad3659cb0c6e2d3535b1b49b4e62e433ac47b0e9da0e6ecd80dc59cb1cce364d6d168359c9b62c768d7139e1c6d21b50ed3986cf0e1e3c36b0d5ad11dc783c71b5a0e66cd39b073639b0d81ab4da9672c1b2cd4d67345c9b52c380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrlrlrll pass_llllrrrrrrllrlrlrrlrrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fc780fb03cd8e6c1cd8dc35ad06f0f0d9a6d3560d9ac733686c1e71b83c786cd4e66c0f1c7339c8de1d8dc41b3b1b23d874f035a72cd00ee3c1e3c3669b36078ce66c6cf1b20d9ce47c3a61ab5a07c70d9b368f1d303f0e9c39bb01cde0e7b035672c78e4dc5806b4d9a33936b16366c6ce721b51ad689cb34d59cb0e3640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrrlrlrl pass_llllrrrrrrllrlrlrrlrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrrlrll pass_llllrrrrrrllrlrlrrlrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fd0e0f31f9bb073e601e7cc1b8371e1dc399c35b46da23a76c1da6e0d9e1c01ee3c0f8e1ccdd9e07c70e66ad681f30e9e6c7360003d1e37cc3a79bb8f01cf98039bb8f000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrrrlrl pass_llllrrrrrrllrlrlrrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrrrll pass_llllrrrrrrllrlrlrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f1c399b3639b40d7398e6c1cd8e7c0d69b3503a7c6c7378079ec1b8371e1ce4d58ec6a78e403669b361c6d26ad5a2d1b39a3c6c356b435a6cd18d9cb1e364d9686c6d48366c7361b586ad689b34da6ac38da47370de83669b3960d9cb1e34d86c3a6a7391bc3b1b21ab5a1ad39668c1ace59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f71e03f303b4e68734e6c38738dc36a356b4479b1b8371e1ab5a0f1c6cd366c1b36366c3603ce37078f0dac1e38d69b343669b361c1f1c399b34d9b035b3639b073639b0d5ad01b4b3535a6cd19c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrrllll pass_llllrrrrrrllrlrlrrlrrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ec3a76c0df34e700dc5c9b4b1ccda36c4da7346720dc6c9b8ce475b439b1c371e1b46d621ab5a0ed39b06cdc386e3c35ad0d66cd1879c783c786ad9a0f1c6cd366c1b3639b0da81cb34dad1672c1b52ce58d69b3471c9b5a2c360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrrrrlll pass_llllrrrrrrllrlrlrrlrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ef703f3c00ff1c0fa0733cf0738db41ccd69b360da7361c1f18d6cd39b03cd8e6c1cd8e6c356b400ff3070798fcd8e6c0f3c3706f0f0d9cb1e34d80f78781f1c399b3c6c8dd874e000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrrrrll pass_llllrrrrrrllrlrlrrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fdc1e7839c707cf03e31ad5b401fc70798d6b4e6c07a379b1ce00df3639c07f1e01ccdad0d9cd139a7361c6d48f34e6c1cd8e70da1ce3c356cd0d69b361c01fcc379b1cd80dee3c00ef78780fcc07e60f0f38dc1b8f0d69b341e38d9b1b3720d9b1cf186d607c70e66cd8d9e340d6e3b1a8f46f01e8dc39bb039669b4d96000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrrrrl pass_llllrrrrrrllrlrlrrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrrrl pass_llllrrrrrrllrlrlrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrrl pass_llllrrrrrrllrlrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrl pass_llllrrrrrrllrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrl pass_llllrrrrrrllrlrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrl pass_llllrrrrrrllrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrll pass_llllrrrrrrllrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7e3b1f1cc60f473a07d83e0f8e743c707d0e3b1b351acd1cd341ccd9a6c68e69b1a6cb07635a8d69ac07d0cecc6cd586b4d61cd8d83a6b61b4d61e386b34d6358d641d98d9ccd8c35a9b340fd987635ac1e3c07d1ce1b0d99b4d6358e41ec3a6b41f863ce8e68d835ce31b336583a7474d83b1b51b3473346acd8d8d91acd8d8d935961b2cd3586b4d63583c719acd8d8d91b34d8e4d65872cd3586b4d63586b2cd356358d6435a6b1ac6c9acd31acd33543666cb1b2cd1ab40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1fb307c0fa1c7d1cda1b0f866d4d68d668d9a0d9b34d1cccd50e9ad1b340e674d6a3668e61ce8e68d8d66a6c6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e37370e6e037370e6c1e370e71b1b340ec6e6c721b998e666a839b8737074d8d9a39a6c1cd8d9a39a6b0d9a6c6cd0734d63668d9a6a3669a9ab078d8d9359a68d9a69aa3559ac0f1b8738e68e69ac1b8e68dc6c3669b1acd06e363668d669a8d669a9ab06d8e4d9a68d9a6a6ac355a6b06cd363668d9a6a3669a9ab0d59a6b0d569ac6b03c6c6cd351b34d4d586ab4d61acd361ab34d6358d91ab34d6358d9359983a6b46cd1cc6b34d8d46b34d8d4d961ab34d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e7c0fe3c0f8f06e371b1b340e7c61d8d9aa03f8e0f31b35439d1cd07b0e9b43c70e66cd351cd34d586ad3586b34d80f31e74731b0766366ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrlrllrlll pass_llllrrrrrrllrlrlrrrlrllrllr

theorem pass_llllrrrrrrllrlrlrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1fe1c0fb03be780f1cf8c07d83ec0f3c1b8e6e1b8e606e39b86e360e6e1cd8734d6359a07c7839e1b8d8d90f19b2c7333501f60fa0f8f06e3c6c6cc1ccd9a639a66a8763668d6683b1b9b1cc1b9a63666a876368d9a1cd8e63669a8d9a6a6ac355a6b0d669b01f1ce86c3e19d8d9a359a39a68399cd34d1cccd580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrlrllrll pass_llllrrrrrrllrlrlrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c73e378078e6e6c680fb81f981f1bc0f1e1bb0e9ac39b1b340f1e1b8e68e66c1b8e68dc6c3669b1acc0dcdc39b07c3c39a6b1b21e33658d96680fb07c1f1b83c786cd8d90f19b2c6cb3436b1b346b341dc3678d8e43672c72cd43a6b46cd0dc6c6c9acd31acd33546acd1acd340
  decide +kernel
